/*
 * pass_class_depends.c — Generate DEPENDS_ON edges between Class nodes.
 *
 * Two sources of class-level dependencies:
 *
 *  1. Method-to-method aggregation:
 *     ClassA ──DEFINES_METHOD──> MethodX ──CALLS──> MethodY <──DEFINES_METHOD── ClassB
 *     becomes: ClassA ──DEPENDS_ON──> ClassB
 *
 *  2. Callee-name class references (crucial for Ruby):
 *     When a call's callee is "User.find" and "User" matches a known class,
 *     create a DEPENDS_ON edge regardless of how the method itself resolved.
 *     This catches references like User.find / User.new / SomeClass.const_get
 *     that would otherwise be lost because `find` isn't defined on User
 *     (it's inherited from ActiveRecord).
 *
 * Runs as a pre-dump pass after enrichment (both full and incremental).
 */
#include "pipeline/pipeline.h"
#include "pipeline/pipeline_internal.h"
#include "graph_buffer/graph_buffer.h"
#include "foundation/log.h"
#include "foundation/compat.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const char *itoa_log(int val) {
    static _Thread_local char buf[32];
    snprintf(buf, sizeof(buf), "%d", val);
    return buf;
}

/* ── Method → owning Class lookup ─────────────────────────── */

typedef struct {
    int64_t method_id;
    int64_t class_id;
} method_owner_t;

static int cmp_method_owner(const void *a, const void *b) {
    int64_t da = ((const method_owner_t *)a)->method_id;
    int64_t db = ((const method_owner_t *)b)->method_id;
    return (da > db) - (da < db);
}

static int64_t lookup_owner(const method_owner_t *table, int count, int64_t method_id) {
    method_owner_t key = {.method_id = method_id, .class_id = -1};
    const method_owner_t *found =
        bsearch(&key, table, (size_t)count, sizeof(method_owner_t), cmp_method_owner);
    return found ? found->class_id : -1;
}

/* ── File/Module → enclosing Class lookup ──────────────────
 * For calls made at the top level of a file (Source label = File),
 * we need to find the primary class defined in that file so we can
 * attribute the call to it. */

typedef struct {
    int64_t source_id; /* File or Module node id */
    int64_t class_id;  /* Representative class in that file/module */
} scope_class_t;

static int cmp_scope_class(const void *a, const void *b) {
    int64_t da = ((const scope_class_t *)a)->source_id;
    int64_t db = ((const scope_class_t *)b)->source_id;
    return (da > db) - (da < db);
}

static int64_t lookup_scope_class(const scope_class_t *table, int count, int64_t source_id) {
    scope_class_t key = {.source_id = source_id, .class_id = -1};
    const scope_class_t *found =
        bsearch(&key, table, (size_t)count, sizeof(scope_class_t), cmp_scope_class);
    return found ? found->class_id : -1;
}

/* ── Class-name lookup (bare name → class id) ─────────────── */

typedef struct {
    const char *name;
    int64_t class_id;
} class_by_name_t;

static int cmp_class_by_name(const void *a, const void *b) {
    return strcmp(((const class_by_name_t *)a)->name, ((const class_by_name_t *)b)->name);
}

/* Find a class by bare name. Returns its id or -1 if not found. */
static int64_t lookup_class_by_name(const class_by_name_t *table, int count,
                                     const char *name, size_t name_len) {
    /* Linear scan since multiple classes may share a name;
     * we find the first match. Optimized via sorted array + binary search below. */
    int lo = 0, hi = count - 1;
    while (lo <= hi) {
        int mid = (lo + hi) / 2;
        int cmp = strncmp(table[mid].name, name, name_len);
        if (cmp == 0 && table[mid].name[name_len] == '\0') {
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

/* ── Class-pair tracking ──────────────────────────────────── */

typedef struct {
    int64_t source_class_id;
    int64_t target_class_id;
    int call_count;
} class_pair_t;

static int cmp_class_pair(const void *a, const void *b) {
    const class_pair_t *pa = (const class_pair_t *)a;
    const class_pair_t *pb = (const class_pair_t *)b;
    if (pa->source_class_id != pb->source_class_id)
        return (pa->source_class_id > pb->source_class_id) -
               (pa->source_class_id < pb->source_class_id);
    return (pa->target_class_id > pb->target_class_id) -
           (pa->target_class_id < pb->target_class_id);
}

/* Append a class pair to the dynamic array, growing as needed. */
static void append_pair(class_pair_t **pairs, int *pair_count, int *pair_cap,
                         int64_t src, int64_t tgt) {
    if (*pair_count >= *pair_cap) {
        int new_cap = *pair_cap * 2;
        class_pair_t *tmp = (class_pair_t *)realloc(*pairs, (size_t)new_cap * sizeof(class_pair_t));
        if (!tmp) return;
        *pairs = tmp;
        *pair_cap = new_cap;
    }
    (*pairs)[*pair_count].source_class_id = src;
    (*pairs)[*pair_count].target_class_id = tgt;
    (*pairs)[*pair_count].call_count = 1;
    (*pair_count)++;
}

/* Extract the "callee" field value from a CALLS edge's properties JSON.
 * Returns a pointer into props (non-owning) and writes the length to *out_len,
 * or NULL if not found.
 *
 * Expected format: {"callee":"User.find",...}  */
static const char *extract_callee(const char *props, size_t *out_len) {
    if (!props) return NULL;
    const char *key = strstr(props, "\"callee\":\"");
    if (!key) return NULL;
    const char *val_start = key + 10; /* past \"callee\":\" */
    const char *val_end = strchr(val_start, '"');
    if (!val_end) return NULL;
    *out_len = (size_t)(val_end - val_start);
    return val_start;
}

/* Extract the class-name prefix from a callee string like "User.find".
 * Returns true and writes the offset/length of the prefix if a dot is present. */
static bool extract_class_prefix(const char *callee, size_t callee_len,
                                  size_t *prefix_len) {
    for (size_t i = 0; i < callee_len; i++) {
        if (callee[i] == '.') {
            *prefix_len = i;
            /* Prefix must start with an uppercase letter to be a likely class
             * reference (Ruby convention). This filters out instance calls
             * like "user.save" or "self.method". */
            if (i > 0 && callee[0] >= 'A' && callee[0] <= 'Z') {
                return true;
            }
            return false;
        }
    }
    return false;
}

int cbm_pipeline_pass_class_depends(cbm_pipeline_ctx_t *ctx) {
    cbm_gbuf_t *gbuf = ctx->gbuf;

    cbm_log_info("pass.start", "pass", "class_depends", NULL);

    /* ── Phase 1: Collect all Class nodes ─────────────────────────── */
    const cbm_gbuf_node_t **classes = NULL;
    int class_count = 0;
    if (cbm_gbuf_find_by_label(gbuf, "Class", &classes, &class_count) != 0 ||
        class_count == 0) {
        cbm_log_info("pass.done", "pass", "class_depends", "edges", "0", NULL);
        return 0;
    }

    /* Build a sorted name→id table. Multiple classes may share a name;
     * we keep only the first (first one wins for ambiguous lookups). */
    class_by_name_t *classes_by_name =
        (class_by_name_t *)malloc((size_t)class_count * sizeof(class_by_name_t));
    if (!classes_by_name) {
        cbm_log_info("pass.done", "pass", "class_depends", "edges", "0", NULL);
        return 0;
    }
    for (int i = 0; i < class_count; i++) {
        classes_by_name[i].name = classes[i]->name ? classes[i]->name : "";
        classes_by_name[i].class_id = classes[i]->id;
    }
    qsort(classes_by_name, (size_t)class_count, sizeof(class_by_name_t), cmp_class_by_name);

    /* ── Phase 2: Build method → owning-class lookup ──────────────── */

    int owner_cap = 0;
    for (int i = 0; i < class_count; i++) {
        const cbm_gbuf_edge_t **dm_edges = NULL;
        int dm_count = 0;
        cbm_gbuf_find_edges_by_source_type(gbuf, classes[i]->id, "DEFINES_METHOD",
                                           &dm_edges, &dm_count);
        owner_cap += dm_count;
    }

    method_owner_t *owners = NULL;
    int owner_count = 0;
    if (owner_cap > 0) {
        owners = (method_owner_t *)malloc((size_t)owner_cap * sizeof(method_owner_t));
        if (owners) {
            for (int i = 0; i < class_count; i++) {
                const cbm_gbuf_edge_t **dm_edges = NULL;
                int dm_count = 0;
                cbm_gbuf_find_edges_by_source_type(gbuf, classes[i]->id, "DEFINES_METHOD",
                                                   &dm_edges, &dm_count);
                for (int j = 0; j < dm_count; j++) {
                    owners[owner_count].method_id = dm_edges[j]->target_id;
                    owners[owner_count].class_id = classes[i]->id;
                    owner_count++;
                }
            }
            qsort(owners, (size_t)owner_count, sizeof(method_owner_t), cmp_method_owner);
        }
    }

    cbm_log_info("pass.class_depends.owners", "methods_mapped", itoa_log(owner_count), NULL);

    /* ── Phase 3: Build scope → representative-class lookup ──────── */

    /* For each class, record its file_path as a key. Then for each File node,
     * find a class that shares the same file_path and use it as the
     * "representative class" of that file. This lets us attribute
     * top-of-file calls to the class defined in that file. */

    scope_class_t *scope_classes = NULL;
    int scope_count = 0;

    const cbm_gbuf_node_t **files = NULL;
    int file_count = 0;
    cbm_gbuf_find_by_label(gbuf, "File", &files, &file_count);

    if (file_count > 0) {
        scope_classes = (scope_class_t *)malloc((size_t)file_count * sizeof(scope_class_t));
        if (scope_classes) {
            for (int f = 0; f < file_count; f++) {
                const char *fp = files[f]->file_path;
                if (!fp) continue;
                /* Find the first class defined in this file. */
                for (int c = 0; c < class_count; c++) {
                    if (classes[c]->file_path && strcmp(classes[c]->file_path, fp) == 0) {
                        scope_classes[scope_count].source_id = files[f]->id;
                        scope_classes[scope_count].class_id = classes[c]->id;
                        scope_count++;
                        break;
                    }
                }
            }
            qsort(scope_classes, (size_t)scope_count, sizeof(scope_class_t), cmp_scope_class);
        }
    }

    cbm_log_info("pass.class_depends.scopes", "files_mapped", itoa_log(scope_count), NULL);

    /* ── Phase 4: Walk ALL CALLS edges ────────────────────────────── */

    int pair_cap = 4096;
    int pair_count = 0;
    class_pair_t *pairs = (class_pair_t *)malloc((size_t)pair_cap * sizeof(class_pair_t));
    if (!pairs) {
        free(owners);
        free(scope_classes);
        free(classes_by_name);
        return 0;
    }

    const cbm_gbuf_edge_t **all_calls = NULL;
    int all_call_count = 0;
    cbm_gbuf_find_edges_by_type(gbuf, "CALLS", &all_calls, &all_call_count);

    int from_method_owner = 0;
    int from_scope = 0;
    int from_callee_prefix = 0;
    int from_inherits = 0;

    /* INHERITS edges (Class ─▶ Class) contribute directly as class-level
     * dependencies. If the language extraction produced them, mirror them
     * into DEPENDS_ON so inheritance is visible in the class graph. */
    const cbm_gbuf_edge_t **all_inherits = NULL;
    int all_inherits_count = 0;
    cbm_gbuf_find_edges_by_type(gbuf, "INHERITS", &all_inherits, &all_inherits_count);
    for (int i = 0; i < all_inherits_count; i++) {
        int64_t s = all_inherits[i]->source_id;
        int64_t t = all_inherits[i]->target_id;
        if (s != t) {
            append_pair(&pairs, &pair_count, &pair_cap, s, t);
            from_inherits++;
        }
    }

    /* Rails DSL edges (ASSOCIATES, INCLUDES, EXTENDS, PREPENDS, ENQUEUES,
     * DELEGATES_TO) also represent real class-level dependencies. Mirror
     * them so the class graph is complete. TRIGGERED_BY and HANDLES are
     * self-edges (metadata only) so skip them here. */
    int from_rails = 0;
    static const char *rails_types[] = {
        "ASSOCIATES", "INCLUDES", "EXTENDS", "PREPENDS", "ENQUEUES",
        "DELEGATES_TO", NULL
    };
    for (int ri = 0; rails_types[ri]; ri++) {
        const cbm_gbuf_edge_t **re = NULL;
        int rc = 0;
        cbm_gbuf_find_edges_by_type(gbuf, rails_types[ri], &re, &rc);
        for (int i = 0; i < rc; i++) {
            int64_t s = re[i]->source_id;
            int64_t t = re[i]->target_id;
            if (s != t) {
                append_pair(&pairs, &pair_count, &pair_cap, s, t);
                from_rails++;
            }
        }
    }

    for (int ci = 0; ci < all_call_count; ci++) {
        const cbm_gbuf_edge_t *edge = all_calls[ci];
        int64_t caller_id = edge->source_id;
        int64_t callee_id = edge->target_id;

        /* Source class: first check if caller is a method of some class,
         * otherwise check if it's in a file with a primary class. */
        int64_t src_class = lookup_owner(owners, owner_count, caller_id);
        if (src_class >= 0) {
            from_method_owner++;
        } else {
            src_class = lookup_scope_class(scope_classes, scope_count, caller_id);
            if (src_class >= 0) from_scope++;
        }
        if (src_class < 0) continue;

        /* Target class (from method-owner lookup): if callee is a method
         * defined by a class, link to that class. */
        int64_t tgt_class = lookup_owner(owners, owner_count, callee_id);
        if (tgt_class >= 0 && tgt_class != src_class) {
            append_pair(&pairs, &pair_count, &pair_cap, src_class, tgt_class);
        }

        /* Target class (from callee-name prefix): parse "User.find" → User. */
        size_t callee_len = 0;
        const char *callee = extract_callee(edge->properties_json, &callee_len);
        if (callee && callee_len > 0) {
            size_t prefix_len = 0;
            if (extract_class_prefix(callee, callee_len, &prefix_len) && prefix_len > 0) {
                int64_t prefix_class =
                    lookup_class_by_name(classes_by_name, class_count, callee, prefix_len);
                if (prefix_class >= 0 && prefix_class != src_class && prefix_class != tgt_class) {
                    append_pair(&pairs, &pair_count, &pair_cap, src_class, prefix_class);
                    from_callee_prefix++;
                }
            }
        }
    }

    free(owners);
    free(scope_classes);
    free(classes_by_name);

    /* itoa_log uses a shared thread-local buffer, so we must format each
     * value into a dedicated buffer before the log call. */
    char b1[16], b2[16], b3[16], b4[16], b5[16];
    snprintf(b1, sizeof(b1), "%d", from_method_owner);
    snprintf(b2, sizeof(b2), "%d", from_scope);
    snprintf(b3, sizeof(b3), "%d", from_callee_prefix);
    snprintf(b4, sizeof(b4), "%d", from_inherits);
    snprintf(b5, sizeof(b5), "%d", from_rails);
    cbm_log_info("pass.class_depends.sources", "from_method_owner", b1,
                 "from_scope", b2, "from_callee_prefix", b3,
                 "from_inherits", b4, "from_rails", b5, NULL);

    if (pair_count == 0) {
        free(pairs);
        cbm_log_info("pass.done", "pass", "class_depends", "edges", "0", NULL);
        return 0;
    }

    /* ── Phase 5: Deduplicate pairs and sum call counts ───────────── */

    qsort(pairs, (size_t)pair_count, sizeof(class_pair_t), cmp_class_pair);

    int unique_count = 0;
    for (int i = 0; i < pair_count; i++) {
        if (unique_count > 0 &&
            pairs[unique_count - 1].source_class_id == pairs[i].source_class_id &&
            pairs[unique_count - 1].target_class_id == pairs[i].target_class_id) {
            pairs[unique_count - 1].call_count += 1;
        } else {
            pairs[unique_count] = pairs[i];
            unique_count++;
        }
    }

    /* ── Phase 6: Insert DEPENDS_ON edges ─────────────────────────── */

    int edge_count = 0;
    for (int i = 0; i < unique_count; i++) {
        char props[128];
        snprintf(props, sizeof(props), "{\"call_count\":%d}", pairs[i].call_count);
        cbm_gbuf_insert_edge(gbuf, pairs[i].source_class_id, pairs[i].target_class_id,
                             "DEPENDS_ON", props);
        edge_count++;
    }

    free(pairs);

    cbm_log_info("pass.done", "pass", "class_depends", "edges", itoa_log(edge_count), NULL);
    return 0;
}
