/*
 * pass_rails_patterns.c — Extract Ruby on Rails-specific structural edges
 * that are invisible to the generic tree-sitter extraction because they
 * are DSL patterns whose arguments (symbols, constants) are not captured
 * as CALL receivers.
 *
 * Emits six edge types:
 *   - ASSOCIATES    : belongs_to / has_many / has_one / has_and_belongs_to_many
 *   - INCLUDES      : include SomeModule
 *   - EXTENDS       : extend SomeModule
 *   - PREPENDS      : prepend SomeModule
 *   - ENQUEUES      : SomeWorker.perform_async / perform_later / perform_in / perform_at
 *   - TRIGGERED_BY  : before_save / after_commit / before_action / etc. → hook_method
 *   - DELEGATES_TO  : delegate :name, to: :target
 *   - HANDLES       : Rails routes → controller#action (config/routes.rb)
 *
 * Strategy: scan every Ruby source file once, line by line, regex-free
 * (just strstr / character walking). For each matched DSL pattern, find
 * the enclosing class via the class-range map built from Class nodes.
 * Resolve target names (association → class name via inflection) and
 * emit edges.
 *
 * Runs as a pre-dump pass after class_depends.
 */
#include "pipeline/pipeline.h"
#include "pipeline/pipeline_internal.h"
#include "graph_buffer/graph_buffer.h"
#include "foundation/log.h"
#include "foundation/compat.h"

#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>

static const char *itoa_rp(int val) {
    static _Thread_local char buf[32];
    snprintf(buf, sizeof(buf), "%d", val);
    return buf;
}

/* ─────────────────── Class-name lookup (shared) ─────────────────── */

typedef struct {
    const char *name;
    int64_t class_id;
    const char *file_path;
} class_by_name_t;

static int cmp_class_by_name(const void *a, const void *b) {
    return strcmp(((const class_by_name_t *)a)->name, ((const class_by_name_t *)b)->name);
}

/* Binary search for any class with the given bare name.
 * Multiple classes can share a name (namespaced in Ruby); we pick the
 * alphabetically-first match on qualified name (= first entry in the
 * sorted-by-name table). Callers can refine if needed. */
static int64_t find_class_by_name(const class_by_name_t *table, int count,
                                   const char *name, size_t name_len) {
    int lo = 0, hi = count - 1;
    while (lo <= hi) {
        int mid = (lo + hi) / 2;
        int cmp = strncmp(table[mid].name, name, name_len);
        if (cmp == 0 && table[mid].name[name_len] == '\0') {
            /* Walk back to first match for determinism */
            while (mid > 0 && strncmp(table[mid - 1].name, name, name_len) == 0 &&
                   table[mid - 1].name[name_len] == '\0') {
                mid--;
            }
            return table[mid].class_id;
        }
        if (cmp < 0 || (cmp == 0 && table[mid].name[name_len] != '\0')) {
            lo = mid + 1;
        } else {
            hi = mid - 1;
        }
    }
    return -1;
}

/* ─────────────────── File → classes-in-file index ───────────────── */

typedef struct {
    int64_t class_id;
    int start_line;
    int end_line;
} class_range_t;

typedef struct {
    const char *file_path;    /* borrowed */
    class_range_t *ranges;    /* owned; sorted by start_line */
    int range_count;
} file_classes_t;

static int cmp_file_classes_path(const void *a, const void *b) {
    return strcmp(((const file_classes_t *)a)->file_path,
                  ((const file_classes_t *)b)->file_path);
}

static int cmp_class_range(const void *a, const void *b) {
    const class_range_t *ra = (const class_range_t *)a;
    const class_range_t *rb = (const class_range_t *)b;
    return ra->start_line - rb->start_line;
}

typedef struct {
    const char *fp;
    int idx;
} class_ref_t;

static int cmp_class_ref_fp(const void *a, const void *b) {
    return strcmp(((const class_ref_t *)a)->fp, ((const class_ref_t *)b)->fp);
}

/* Find the innermost class enclosing the given line. Picks the class
 * whose range starts latest but contains line. */
static int64_t innermost_class_at(const file_classes_t *fc, int line) {
    int64_t best = -1;
    int best_start = -1;
    for (int i = 0; i < fc->range_count; i++) {
        const class_range_t *cr = &fc->ranges[i];
        if (cr->start_line <= line && line <= cr->end_line && cr->start_line > best_start) {
            best = cr->class_id;
            best_start = cr->start_line;
        }
    }
    return best;
}

/* ─────────────────── Inflection helpers ────────────────────────── */

/* Camelize "fleet_company" → "FleetCompany". Writes null-terminated. */
static void camelize(const char *src, char *dst, size_t dst_len) {
    size_t di = 0;
    int cap = 1;
    for (size_t i = 0; src[i] && di + 1 < dst_len; i++) {
        char c = src[i];
        if (c == '_') {
            cap = 1;
            continue;
        }
        if (cap) {
            dst[di++] = (char)(c >= 'a' && c <= 'z' ? c - 32 : c);
            cap = 0;
        } else {
            dst[di++] = c;
        }
    }
    dst[di] = '\0';
}

/* Singularize "jobs" → "job", "companies" → "company", "glasses" → "glass".
 * Conservative rules — keeps original on failure. */
static void singularize(const char *src, char *dst, size_t dst_len) {
    size_t len = strlen(src);
    if (len == 0 || dst_len == 0) {
        if (dst_len > 0) dst[0] = '\0';
        return;
    }

    /* ies → y (companies → company) */
    if (len >= 3 && strcmp(src + len - 3, "ies") == 0) {
        size_t keep = len - 3;
        if (keep + 1 < dst_len) {
            memcpy(dst, src, keep);
            dst[keep] = 'y';
            dst[keep + 1] = '\0';
            return;
        }
    }

    /* ses / xes / zes / shes / ches → -s/-x/-z/-sh/-ch (classes → class) */
    if (len >= 3 && strcmp(src + len - 2, "es") == 0) {
        char pre = src[len - 3];
        if (pre == 's' || pre == 'x' || pre == 'z' ||
            (len >= 4 && (strncmp(src + len - 4, "sh", 2) == 0 ||
                          strncmp(src + len - 4, "ch", 2) == 0))) {
            size_t keep = len - 2;
            if (keep + 1 <= dst_len) {
                memcpy(dst, src, keep);
                dst[keep] = '\0';
                return;
            }
        }
    }

    /* Trailing s (jobs → job); skip if ss (boss stays boss) */
    if (len >= 2 && src[len - 1] == 's' && src[len - 2] != 's') {
        size_t keep = len - 1;
        if (keep + 1 <= dst_len) {
            memcpy(dst, src, keep);
            dst[keep] = '\0';
            return;
        }
    }

    /* Fallback: copy as-is */
    if (len + 1 <= dst_len) {
        memcpy(dst, src, len + 1);
    } else {
        memcpy(dst, src, dst_len - 1);
        dst[dst_len - 1] = '\0';
    }
}

/* ─────────────────── File I/O ──────────────────────────────────── */

static char *read_whole_file(const char *repo_path, const char *rel_path,
                              size_t *out_size) {
    char full[4096];
    snprintf(full, sizeof(full), "%s/%s", repo_path, rel_path);
    FILE *f = fopen(full, "rb");
    if (!f) return NULL;
    struct stat st;
    if (fstat(fileno(f), &st) != 0 || st.st_size <= 0) {
        fclose(f);
        return NULL;
    }
    size_t sz = (size_t)st.st_size;
    /* Safety cap: don't read files >5MB (shouldn't have Ruby files that big) */
    if (sz > 5 * 1024 * 1024) {
        fclose(f);
        return NULL;
    }
    char *buf = (char *)malloc(sz + 1);
    if (!buf) {
        fclose(f);
        return NULL;
    }
    size_t got = fread(buf, 1, sz, f);
    fclose(f);
    buf[got] = '\0';
    *out_size = got;
    return buf;
}

/* ─────────────────── Line-level parsing helpers ────────────────── */

/* Skip whitespace, returning pointer to first non-ws char. */
static const char *skip_ws(const char *p) {
    while (*p == ' ' || *p == '\t') p++;
    return p;
}

/* Check if prefix matches at p, then the following char is a word boundary
 * (space, tab, newline, or end). Returns pointer past the prefix+any ws,
 * or NULL if no match. */
static const char *match_kw(const char *p, const char *kw) {
    size_t klen = strlen(kw);
    if (strncmp(p, kw, klen) != 0) return NULL;
    char after = p[klen];
    /* Word-boundary check: next char must not be letter/digit/underscore */
    if ((after >= 'a' && after <= 'z') || (after >= 'A' && after <= 'Z') ||
        (after >= '0' && after <= '9') || after == '_') {
        return NULL;
    }
    return p + klen;
}

/* Extract an identifier (letters, digits, underscore) from p into dst.
 * Returns pointer past the identifier, or NULL if none found. */
static const char *extract_ident(const char *p, char *dst, size_t dst_len) {
    size_t di = 0;
    while ((*p >= 'a' && *p <= 'z') || (*p >= 'A' && *p <= 'Z') ||
           (*p >= '0' && *p <= '9') || *p == '_') {
        if (di + 1 < dst_len) dst[di++] = *p;
        p++;
    }
    if (di == 0) return NULL;
    dst[di] = '\0';
    return p;
}

/* Extract a Ruby constant, possibly namespaced (e.g., Foo::Bar::Baz).
 * Returns pointer past the constant, or NULL if none found. */
static const char *extract_constant(const char *p, char *dst, size_t dst_len) {
    size_t di = 0;
    if (!(*p >= 'A' && *p <= 'Z')) return NULL;
    while ((*p >= 'a' && *p <= 'z') || (*p >= 'A' && *p <= 'Z') ||
           (*p >= '0' && *p <= '9') || *p == '_' ||
           (p[0] == ':' && p[1] == ':')) {
        if (di + 1 < dst_len) dst[di++] = *p;
        p++;
    }
    dst[di] = '\0';
    return p;
}

/* Extract a symbol literal: :name → returns "name". Must start with ':'. */
static const char *extract_symbol(const char *p, char *dst, size_t dst_len) {
    if (*p != ':') return NULL;
    if (p[1] == ':') return NULL; /* :: - not a symbol */
    p++;
    return extract_ident(p, dst, dst_len);
}

/* Extract a quoted string value between ' ' or " ". */
static const char *extract_string(const char *p, char *dst, size_t dst_len) {
    char quote = *p;
    if (quote != '\'' && quote != '"') return NULL;
    p++;
    size_t di = 0;
    while (*p && *p != quote && *p != '\n') {
        if (di + 1 < dst_len) dst[di++] = *p;
        p++;
    }
    dst[di] = '\0';
    if (*p != quote) return NULL;
    return p + 1;
}

/* Look for option 'class_name:' or ':class_name =>' in a line after a DSL
 * call, and extract the quoted class name. Returns true if found. */
static bool find_class_name_option(const char *p, char *dst, size_t dst_len) {
    const char *cn = strstr(p, "class_name");
    if (!cn) return false;
    cn += strlen("class_name");
    /* Accept ':' or space-colon (symbol-rocket hash style) */
    while (*cn == ' ' || *cn == '\t' || *cn == ':' || *cn == '>' || *cn == '=') cn++;
    if (*cn == '\'' || *cn == '"') {
        const char *end = extract_string(cn, dst, dst_len);
        return end != NULL;
    }
    return false;
}

/* ─────────────────── Edge emission ──────────────────────────────── */

static void emit_edge(cbm_gbuf_t *gb, int64_t src, int64_t tgt,
                       const char *type, const char *props) {
    if (src < 0 || tgt < 0) return;
    /* Reject self-edges for relational types only. TRIGGERED_BY and
     * HANDLES are metadata self-edges (callback/route registration on
     * the class itself) and should be permitted. */
    if (src == tgt && strcmp(type, "TRIGGERED_BY") != 0 &&
        strcmp(type, "HANDLES") != 0 &&
        strcmp(type, "ASSOCIATES") != 0 &&
        strcmp(type, "DELEGATES_TO") != 0) {
        return;
    }
    cbm_gbuf_insert_edge(gb, src, tgt, type, props);
}

/* ─────────────────── Pattern scanners ──────────────────────────── */

typedef struct {
    int associates;
    int includes;
    int extends;
    int prepends;
    int enqueues;
    int triggered_by;
    int delegates_to;
    int handles;
} pattern_counts_t;

/* Scan one line for Rails DSL patterns that define class-level relationships. */
static void scan_line(cbm_gbuf_t *gb, const char *line, int line_no,
                      const file_classes_t *fc,
                      const class_by_name_t *classes_by_name, int class_count,
                      pattern_counts_t *counts, bool is_routes_file) {
    const char *p = skip_ws(line);
    if (*p == '\0' || *p == '#' || *p == '\n') return;

    int64_t src_class = innermost_class_at(fc, line_no);

    /* ─── Associations ─── */
    {
        const char *after = NULL;
        const char *kind = NULL;
        if ((after = match_kw(p, "belongs_to"))) kind = "belongs_to";
        else if ((after = match_kw(p, "has_many"))) kind = "has_many";
        else if ((after = match_kw(p, "has_one"))) kind = "has_one";
        else if ((after = match_kw(p, "has_and_belongs_to_many"))) kind = "has_and_belongs_to_many";

        if (kind && src_class >= 0) {
            after = skip_ws(after);
            char assoc_name[128] = {0};
            const char *after_sym = extract_symbol(after, assoc_name, sizeof(assoc_name));
            if (after_sym && assoc_name[0]) {
                /* Determine target class name */
                char class_name[256] = {0};
                if (find_class_name_option(after_sym, class_name, sizeof(class_name))) {
                    /* class_name override */
                } else if (strcmp(kind, "has_many") == 0 ||
                           strcmp(kind, "has_and_belongs_to_many") == 0) {
                    char singular[128] = {0};
                    singularize(assoc_name, singular, sizeof(singular));
                    camelize(singular, class_name, sizeof(class_name));
                } else {
                    camelize(assoc_name, class_name, sizeof(class_name));
                }

                /* Check for polymorphic: true */
                bool polymorphic = (strstr(after_sym, "polymorphic") != NULL &&
                                     strstr(after_sym, "true") != NULL);

                if (polymorphic) {
                    /* Don't emit a target; just record on the source class. */
                    counts->associates++;
                } else if (class_name[0]) {
                    int64_t tgt = find_class_by_name(classes_by_name, class_count,
                                                      class_name, strlen(class_name));
                    if (tgt >= 0) {
                        char props[256];
                        snprintf(props, sizeof(props),
                                 "{\"kind\":\"%s\",\"name\":\"%s\"}", kind, assoc_name);
                        emit_edge(gb, src_class, tgt, "ASSOCIATES", props);
                        counts->associates++;
                    }
                }
                return;
            }
        }
    }

    /* ─── include / extend / prepend ─── */
    {
        const char *after = NULL;
        const char *edge_type = NULL;
        int *counter = NULL;
        if ((after = match_kw(p, "include"))) {
            edge_type = "INCLUDES"; counter = &counts->includes;
        } else if ((after = match_kw(p, "extend"))) {
            edge_type = "EXTENDS"; counter = &counts->extends;
        } else if ((after = match_kw(p, "prepend"))) {
            edge_type = "PREPENDS"; counter = &counts->prepends;
        }

        if (edge_type && src_class >= 0) {
            after = skip_ws(after);
            char mod[256] = {0};
            if (extract_constant(after, mod, sizeof(mod)) && mod[0]) {
                /* Resolve via bare last segment */
                const char *bare = strrchr(mod, ':');
                if (bare && *(bare + 1)) bare += 1;
                else bare = mod;
                int64_t tgt = find_class_by_name(classes_by_name, class_count,
                                                  bare, strlen(bare));
                if (tgt >= 0) {
                    char props[256];
                    snprintf(props, sizeof(props), "{\"module\":\"%s\"}", mod);
                    emit_edge(gb, src_class, tgt, edge_type, props);
                    (*counter)++;
                }
                return;
            }
        }
    }

    /* ─── Callbacks (before_save :method, after_commit :notify, etc.) ─── */
    {
        static const char *callbacks[] = {
            "before_validation", "after_validation",
            "before_save", "after_save", "around_save",
            "before_create", "after_create", "around_create",
            "before_update", "after_update", "around_update",
            "before_destroy", "after_destroy", "around_destroy",
            "before_commit", "after_commit", "after_rollback",
            "before_action", "after_action", "around_action",
            "skip_before_action", "skip_after_action",
            "before_filter", "after_filter",
            "after_find", "after_initialize", "after_touch",
            NULL
        };
        for (int i = 0; callbacks[i]; i++) {
            const char *after = match_kw(p, callbacks[i]);
            if (!after || src_class < 0) continue;
            after = skip_ws(after);
            char method_name[128] = {0};
            if (extract_symbol(after, method_name, sizeof(method_name)) && method_name[0]) {
                char props[256];
                snprintf(props, sizeof(props), "{\"hook\":\"%s\",\"method\":\"%s\"}",
                         callbacks[i], method_name);
                /* Self-edge with metadata captures the hook.
                 * Also search for the hook method on the class to emit
                 * a proper edge from the class to its method. */
                /* For now, emit a self-edge on the class as metadata. */
                emit_edge(gb, src_class, src_class, "TRIGGERED_BY", props);
                counts->triggered_by++;
            }
            return;
        }
    }

    /* ─── delegate :name, :email, to: :user ─── */
    {
        const char *after = match_kw(p, "delegate");
        if (after && src_class >= 0) {
            /* Find 'to:' to locate the target */
            const char *to_kw = strstr(after, "to:");
            if (to_kw) {
                const char *q = skip_ws(to_kw + 3);
                char target_name[128] = {0};
                bool is_class_target = false;
                if (*q == ':') {
                    if (!extract_symbol(q, target_name, sizeof(target_name))) {
                        return;
                    }
                } else if ((*q >= 'A' && *q <= 'Z')) {
                    /* delegate :foo, to: SomeClass */
                    extract_constant(q, target_name, sizeof(target_name));
                    is_class_target = true;
                }

                if (!target_name[0]) return;

                /* If the target name is a class reference, resolve directly.
                 * Otherwise treat as an attribute/method delegation — emit a
                 * self-edge with the attribute name as metadata (we can't
                 * always resolve attribute-based delegations statically). */
                if (is_class_target) {
                    int64_t tgt = find_class_by_name(classes_by_name, class_count,
                                                      target_name, strlen(target_name));
                    if (tgt >= 0) {
                        char props[256];
                        snprintf(props, sizeof(props),
                                 "{\"to\":\"%s\"}", target_name);
                        emit_edge(gb, src_class, tgt, "DELEGATES_TO", props);
                        counts->delegates_to++;
                    }
                } else {
                    /* Attribute delegation: leave a metadata edge on self */
                    char props[256];
                    snprintf(props, sizeof(props),
                             "{\"to\":\":%s\"}", target_name);
                    emit_edge(gb, src_class, src_class, "DELEGATES_TO", props);
                    counts->delegates_to++;
                }
            }
            return;
        }
    }

    /* ─── Routes (only in config/routes.rb files) ─── */
    if (is_routes_file) {
        /* resources :jobs → JobsController */
        static const char *resource_kws[] = {"resources", "resource", NULL};
        for (int i = 0; resource_kws[i]; i++) {
            const char *after = match_kw(p, resource_kws[i]);
            if (!after) continue;
            after = skip_ws(after);
            char sym[128] = {0};
            if (extract_symbol(after, sym, sizeof(sym)) && sym[0]) {
                char controller_name[256];
                char camel[128];
                camelize(sym, camel, sizeof(camel));
                snprintf(controller_name, sizeof(controller_name), "%sController", camel);
                int64_t ctrl = find_class_by_name(classes_by_name, class_count,
                                                   controller_name, strlen(controller_name));
                if (ctrl >= 0) {
                    char props[256];
                    snprintf(props, sizeof(props),
                             "{\"kind\":\"%s\",\"resource\":\"%s\"}",
                             resource_kws[i], sym);
                    /* Self-referential HANDLES edge on the controller.
                     * (Route nodes would be ideal but complex to resolve
                     * exhaustively from resources DSL.) */
                    emit_edge(gb, ctrl, ctrl, "HANDLES", props);
                    counts->handles++;
                }
                return;
            }
        }

        /* get/post/put/patch/delete 'path' => 'controller#action'  or
         * get 'path', to: 'controller#action' */
        static const char *verb_kws[] = {"get", "post", "put", "patch", "delete", NULL};
        for (int i = 0; verb_kws[i]; i++) {
            const char *after = match_kw(p, verb_kws[i]);
            if (!after) continue;
            /* Look for a quoted 'controller#action' on the line */
            const char *hash = strchr(after, '#');
            if (!hash) continue;
            /* Walk left to find opening quote */
            const char *q_start = hash;
            while (q_start > after && *q_start != '\'' && *q_start != '"') q_start--;
            if (*q_start != '\'' && *q_start != '"') continue;
            char quote = *q_start;
            const char *name_start = q_start + 1;
            const char *name_end = strchr(name_start, quote);
            if (!name_end || name_end <= hash) continue;
            /* Extract controller part */
            char controller_snake[128] = {0};
            size_t ctrl_len = (size_t)(hash - name_start);
            if (ctrl_len >= sizeof(controller_snake)) ctrl_len = sizeof(controller_snake) - 1;
            memcpy(controller_snake, name_start, ctrl_len);
            controller_snake[ctrl_len] = '\0';
            /* Extract action */
            char action[128] = {0};
            size_t action_len = (size_t)(name_end - hash - 1);
            if (action_len >= sizeof(action)) action_len = sizeof(action) - 1;
            memcpy(action, hash + 1, action_len);
            action[action_len] = '\0';
            /* Camelize controller_snake → XxxController */
            char controller_name[256];
            char camel[128];
            camelize(controller_snake, camel, sizeof(camel));
            snprintf(controller_name, sizeof(controller_name), "%sController", camel);
            int64_t ctrl = find_class_by_name(classes_by_name, class_count,
                                               controller_name, strlen(controller_name));
            if (ctrl >= 0) {
                char props[512];
                snprintf(props, sizeof(props),
                         "{\"verb\":\"%s\",\"action\":\"%s\"}", verb_kws[i], action);
                emit_edge(gb, ctrl, ctrl, "HANDLES", props);
                counts->handles++;
            }
            return;
        }
    }
}

/* Scan a file for "Worker.perform_async" style enqueue sites across the
 * whole source (not line-anchored; worker names can appear mid-line). */
static void scan_worker_enqueues(cbm_gbuf_t *gb, const char *source,
                                  const file_classes_t *fc,
                                  const class_by_name_t *classes_by_name, int class_count,
                                  pattern_counts_t *counts) {
    static const char *methods[] = {
        ".perform_async", ".perform_later", ".perform_in", ".perform_at",
        ".perform_bulk",
        NULL
    };
    for (int m = 0; methods[m]; m++) {
        const char *p = source;
        while ((p = strstr(p, methods[m])) != NULL) {
            /* Walk back to find the receiver (must be a Ruby constant). */
            const char *end = p;
            const char *start = p;
            while (start > source) {
                char c = *(start - 1);
                if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
                    (c >= '0' && c <= '9') || c == '_' ||
                    (start - 2 >= source && *(start - 1) == ':' && *(start - 2) == ':')) {
                    start--;
                } else {
                    break;
                }
            }
            if (end > start && *start >= 'A' && *start <= 'Z') {
                char worker[256] = {0};
                size_t len = (size_t)(end - start);
                if (len >= sizeof(worker)) len = sizeof(worker) - 1;
                memcpy(worker, start, len);
                worker[len] = '\0';

                /* Resolve via bare last segment */
                const char *bare = strrchr(worker, ':');
                if (bare && *(bare + 1)) bare += 1;
                else bare = worker;

                int64_t tgt = find_class_by_name(classes_by_name, class_count,
                                                  bare, strlen(bare));
                if (tgt >= 0) {
                    /* Compute source: innermost class at the line of 'p' */
                    int line_no = 1;
                    for (const char *s = source; s < p; s++) {
                        if (*s == '\n') line_no++;
                    }
                    int64_t src = innermost_class_at(fc, line_no);
                    if (src >= 0 && src != tgt) {
                        char props[256];
                        snprintf(props, sizeof(props),
                                 "{\"worker\":\"%s\",\"method\":\"%s\"}", worker,
                                 methods[m] + 1);
                        emit_edge(gb, src, tgt, "ENQUEUES", props);
                        counts->enqueues++;
                    }
                }
            }
            p += strlen(methods[m]);
        }
    }
}

/* ─────────────────── Main pass ─────────────────────────────────── */

int cbm_pipeline_pass_rails_patterns(cbm_pipeline_ctx_t *ctx) {
    cbm_gbuf_t *gbuf = ctx->gbuf;
    cbm_log_info("pass.start", "pass", "rails_patterns", NULL);

    if (!ctx->repo_path) {
        cbm_log_info("pass.done", "pass", "rails_patterns", "reason",
                     "no_repo_path", NULL);
        return 0;
    }

    /* Build class-by-name lookup */
    const cbm_gbuf_node_t **classes = NULL;
    int class_count = 0;
    if (cbm_gbuf_find_by_label(gbuf, "Class", &classes, &class_count) != 0 ||
        class_count == 0) {
        cbm_log_info("pass.done", "pass", "rails_patterns", "reason",
                     "no_classes", NULL);
        return 0;
    }
    class_by_name_t *classes_by_name =
        (class_by_name_t *)malloc((size_t)class_count * sizeof(class_by_name_t));
    if (!classes_by_name) return 0;
    for (int i = 0; i < class_count; i++) {
        classes_by_name[i].name = classes[i]->name ? classes[i]->name : "";
        classes_by_name[i].class_id = classes[i]->id;
        classes_by_name[i].file_path = classes[i]->file_path;
    }
    qsort(classes_by_name, (size_t)class_count, sizeof(class_by_name_t),
          cmp_class_by_name);

    /* Build file → classes-in-file index. First, group classes by file_path. */
    /* We'll build a sorted-by-path array with per-file class ranges. */
    class_ref_t *refs = (class_ref_t *)malloc((size_t)class_count * sizeof(class_ref_t));
    if (!refs) {
        free(classes_by_name);
        return 0;
    }
    int valid = 0;
    for (int i = 0; i < class_count; i++) {
        if (classes[i]->file_path && classes[i]->file_path[0]) {
            refs[valid].fp = classes[i]->file_path;
            refs[valid].idx = i;
            valid++;
        }
    }
    /* Sort refs by file_path */
    qsort(refs, (size_t)valid, sizeof(class_ref_t), cmp_class_ref_fp);

    /* Count distinct files */
    int file_count = 0;
    for (int i = 0; i < valid; i++) {
        if (i == 0 || strcmp(refs[i].fp, refs[i - 1].fp) != 0) file_count++;
    }

    file_classes_t *file_table =
        (file_classes_t *)malloc((size_t)file_count * sizeof(file_classes_t));
    if (!file_table) {
        free(refs);
        free(classes_by_name);
        return 0;
    }

    int fi = 0;
    int run_start = 0;
    for (int i = 0; i < valid; i++) {
        bool is_last = (i == valid - 1);
        bool next_diff = !is_last && strcmp(refs[i].fp, refs[i + 1].fp) != 0;
        if (is_last || next_diff) {
            int run_len = i - run_start + 1;
            file_table[fi].file_path = refs[run_start].fp;
            file_table[fi].ranges =
                (class_range_t *)malloc((size_t)run_len * sizeof(class_range_t));
            file_table[fi].range_count = run_len;
            if (file_table[fi].ranges) {
                for (int j = 0; j < run_len; j++) {
                    int cidx = refs[run_start + j].idx;
                    file_table[fi].ranges[j].class_id = classes[cidx]->id;
                    file_table[fi].ranges[j].start_line = classes[cidx]->start_line;
                    file_table[fi].ranges[j].end_line = classes[cidx]->end_line;
                }
                qsort(file_table[fi].ranges, (size_t)run_len, sizeof(class_range_t),
                      cmp_class_range);
            }
            fi++;
            run_start = i + 1;
        }
    }
    free(refs);

    /* Sort file_table by file_path for binary search */
    qsort(file_table, (size_t)file_count, sizeof(file_classes_t),
          cmp_file_classes_path);

    /* ─── Scan each file ─── */
    pattern_counts_t counts = {0};
    int files_scanned = 0;

    /* Routes files (config/routes.rb, config/routes/SUB.rb) don't contain
     * class definitions so they won't be in file_table. Scan them
     * separately by enumerating File nodes. */
    const cbm_gbuf_node_t **all_files = NULL;
    int all_files_count = 0;
    cbm_gbuf_find_by_label(gbuf, "File", &all_files, &all_files_count);
    /* Empty pseudo-file_classes for route files (no enclosing class context;
     * route handlers resolve to controllers, emitted as self-edges). */
    file_classes_t empty_fc = {.file_path = NULL, .ranges = NULL, .range_count = 0};
    for (int i = 0; i < all_files_count; i++) {
        const char *fp = all_files[i]->file_path;
        if (!fp) continue;
        /* Only routes files without an associated class entry */
        if (strstr(fp, "config/routes") == NULL) continue;
        size_t fplen = strlen(fp);
        if (fplen < 3 || strcmp(fp + fplen - 3, ".rb") != 0) continue;
        /* Skip if this file is already in file_table (shouldn't happen
         * for routes, but be safe). */
        file_classes_t key = {.file_path = fp, .ranges = NULL, .range_count = 0};
        const file_classes_t *existing = (const file_classes_t *)bsearch(
            &key, file_table, (size_t)file_count, sizeof(file_classes_t),
            cmp_file_classes_path);
        if (existing) continue;

        size_t src_size = 0;
        char *source = read_whole_file(ctx->repo_path, fp, &src_size);
        if (!source) continue;
        files_scanned++;
        empty_fc.file_path = fp;
        const char *line_start = source;
        int line_no = 1;
        for (const char *p = source; *p; p++) {
            if (*p == '\n') {
                char saved = *p;
                ((char *)p)[0] = '\0';
                scan_line(gbuf, line_start, line_no, &empty_fc,
                          classes_by_name, class_count, &counts, true);
                ((char *)p)[0] = saved;
                line_start = p + 1;
                line_no++;
            }
        }
        if (line_start < source + src_size) {
            scan_line(gbuf, line_start, line_no, &empty_fc,
                      classes_by_name, class_count, &counts, true);
        }
        free(source);
    }

    for (int f = 0; f < file_count; f++) {
        const char *fp = file_table[f].file_path;
        /* Only scan Ruby files */
        size_t fplen = strlen(fp);
        if (fplen < 3 || strcmp(fp + fplen - 3, ".rb") != 0) continue;

        size_t src_size = 0;
        char *source = read_whole_file(ctx->repo_path, fp, &src_size);
        if (!source) continue;
        files_scanned++;

        bool is_routes = (strstr(fp, "config/routes") != NULL);

        /* Scan line by line */
        const char *line_start = source;
        int line_no = 1;
        for (const char *p = source; *p; p++) {
            if (*p == '\n') {
                /* Temporarily null-terminate for scan */
                char saved = *p;
                ((char *)p)[0] = '\0';
                scan_line(gbuf, line_start, line_no, &file_table[f],
                          classes_by_name, class_count, &counts, is_routes);
                ((char *)p)[0] = saved;
                line_start = p + 1;
                line_no++;
            }
        }
        /* Last line (no trailing newline) */
        if (line_start < source + src_size) {
            scan_line(gbuf, line_start, line_no, &file_table[f],
                      classes_by_name, class_count, &counts, is_routes);
        }

        /* Worker enqueues: cross-line scan on the full source */
        scan_worker_enqueues(gbuf, source, &file_table[f],
                              classes_by_name, class_count, &counts);

        free(source);
    }

    /* Cleanup */
    for (int f = 0; f < file_count; f++) {
        free(file_table[f].ranges);
    }
    free(file_table);
    free(classes_by_name);

    /* Logging: separate buffers because itoa_rp uses TL storage. */
    char b1[16], b2[16], b3[16], b4[16], b5[16], b6[16], b7[16], b8[16];
    snprintf(b1, sizeof(b1), "%d", counts.associates);
    snprintf(b2, sizeof(b2), "%d", counts.includes);
    snprintf(b3, sizeof(b3), "%d", counts.extends);
    snprintf(b4, sizeof(b4), "%d", counts.prepends);
    snprintf(b5, sizeof(b5), "%d", counts.enqueues);
    snprintf(b6, sizeof(b6), "%d", counts.triggered_by);
    snprintf(b7, sizeof(b7), "%d", counts.delegates_to);
    snprintf(b8, sizeof(b8), "%d", counts.handles);
    cbm_log_info("pass.rails_patterns.stats",
                 "files", itoa_rp(files_scanned),
                 "associates", b1, "includes", b2, "extends", b3,
                 "prepends", b4, "enqueues", b5, "triggered_by", b6,
                 "delegates_to", b7, "handles", b8, NULL);

    int total = counts.associates + counts.includes + counts.extends +
                counts.prepends + counts.enqueues + counts.triggered_by +
                counts.delegates_to + counts.handles;
    cbm_log_info("pass.done", "pass", "rails_patterns",
                 "edges", itoa_rp(total), NULL);
    return 0;
}
