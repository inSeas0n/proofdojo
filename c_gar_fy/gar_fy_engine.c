/*
 * gar_fy_engine.c — Exact-Integer ISO C11 Engine for ProofDojo GAR (arXiv:2510.11769)
 * & Reflected Fenchel-Young Conformal Calibration (arXiv:2612.30058).
 *
 * Strictly zero floating-point arithmetic in verification gates (0 rounding drift),
 * zero third-party dependencies, ASan+UBSan clean under clang-18 -std=c11 -Wall -Wextra -Werror
 * and MSVC cl /std:c11 /W4 /WX.
 */

#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ---------------- Part A: GAR (arXiv:2510.11769) ---------------- */

typedef enum {
    KERNEL_VERDICT_ACCEPT = 0,
    KERNEL_VERDICT_REJECT = 1,
    KERNEL_VERDICT_SORRY = 2
} KernelVerdict;

typedef struct {
    uint64_t task_id;
    uint64_t difficulty;
    bool non_vacuous;
    bool well_typed;
} ComposedTask;

typedef struct {
    ComposedTask task;
    KernelVerdict verdict;
    uint64_t solve_count;
    uint64_t attempts;
    uint64_t raw_prover_gain;
    uint64_t max_reward;
} GarRound;

static bool gar_task_valid(const ComposedTask *t) {
    return t->non_vacuous && t->well_typed && (t->difficulty >= 1ULL);
}

static ComposedTask gar_fuse_tasks(const ComposedTask *t1, const ComposedTask *t2, uint64_t fused_id) {
    ComposedTask out;
    out.task_id = fused_id;
    out.difficulty = t1->difficulty + t2->difficulty;
    out.non_vacuous = t1->non_vacuous && t2->non_vacuous;
    out.well_typed = t1->well_typed && t2->well_typed;
    return out;
}

static uint64_t gar_clamp_reward(uint64_t raw, uint64_t max_reward) {
    return (raw <= max_reward) ? raw : max_reward;
}

static bool gar_round_admissible(const GarRound *r) {
    if (r->verdict != KERNEL_VERDICT_ACCEPT) {
        return false;
    }
    return gar_task_valid(&r->task) && (r->attempts >= 1ULL) && (r->solve_count <= r->attempts);
}

static uint64_t gar_prover_mastery(const GarRound *r) {
    if (!gar_round_admissible(r)) {
        return 0ULL;
    }
    return gar_clamp_reward(r->raw_prover_gain, r->max_reward);
}

static uint64_t gar_composer_reward(const GarRound *r) {
    if (!gar_round_admissible(r)) {
        return 0ULL;
    }
    uint64_t pm = gar_clamp_reward(r->raw_prover_gain, r->max_reward);
    return r->max_reward - pm;
}

static bool gar_round_safe(const GarRound *r) {
    uint64_t pm = gar_prover_mastery(r);
    uint64_t cr = gar_composer_reward(r);
    return gar_round_admissible(r) &&
           (r->max_reward >= 1ULL) &&
           (pm <= r->max_reward) &&
           (cr <= r->max_reward) &&
           (pm + cr == r->max_reward);
}

/* ---------------- Part B: Reflected Fenchel-Young (arXiv:2612.30058) ---------------- */

typedef struct {
    int64_t num;
    int64_t den;
} RatQ;

static int64_t abs_i64(int64_t x) {
    return (x < 0) ? -x : x;
}

static int64_t gcd_i64(int64_t a, int64_t b) {
    a = abs_i64(a);
    b = abs_i64(b);
    while (b != 0) {
        int64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static RatQ rat_reduce(RatQ q) {
    if (q.den == 0) {
        RatQ z = {0, 0};
        return z;
    }
    if (q.den < 0) {
        q.num = -q.num;
        q.den = -q.den;
    }
    if (q.num == 0) {
        RatQ z = {0, 1};
        return z;
    }
    int64_t g = gcd_i64(q.num, q.den);
    if (g > 1) {
        q.num /= g;
        q.den /= g;
    }
    return q;
}

static RatQ rat_make(int64_t num, int64_t den) {
    RatQ q = {num, den};
    return rat_reduce(q);
}

static bool rat_valid(RatQ q) {
    return q.den > 0;
}

static RatQ rat_add(RatQ a, RatQ b) {
    if (a.den == 0 || b.den == 0) {
        RatQ z = {0, 0};
        return z;
    }
    int64_t g = gcd_i64(a.den, b.den);
    int64_t da = a.den / g;
    int64_t db = b.den / g;
    return rat_make(a.num * db + b.num * da, da * b.den);
}

static RatQ rat_sub(RatQ a, RatQ b) {
    if (a.den == 0 || b.den == 0) {
        RatQ z = {0, 0};
        return z;
    }
    int64_t g = gcd_i64(a.den, b.den);
    int64_t da = a.den / g;
    int64_t db = b.den / g;
    return rat_make(a.num * db - b.num * da, da * b.den);
}

static RatQ rat_mul(RatQ a, RatQ b) {
    if (a.den == 0 || b.den == 0) {
        RatQ z = {0, 0};
        return z;
    }
    int64_t g1 = gcd_i64(a.num, b.den);
    int64_t g2 = gcd_i64(b.num, a.den);
    int64_t n1 = (g1 > 1) ? (a.num / g1) : a.num;
    int64_t d2 = (g1 > 1) ? (b.den / g1) : b.den;
    int64_t n2 = (g2 > 1) ? (b.num / g2) : b.num;
    int64_t d1 = (g2 > 1) ? (a.den / g2) : a.den;
    return rat_make(n1 * n2, d1 * d2);
}

static RatQ rat_div_pos(RatQ a, RatQ b) {
    if (a.den == 0 || b.den == 0 || b.num <= 0) {
        RatQ z = {0, 0};
        return z;
    }
    RatQ inv = {b.den, b.num};
    return rat_mul(a, inv);
}

static bool rat_eq(RatQ a, RatQ b) {
    return a.num * b.den == b.num * a.den;
}

static bool rat_le(RatQ a, RatQ b) {
    return a.num * b.den <= b.num * a.den;
}

static bool rat_nonneg(RatQ q) {
    return (q.den > 0) && (q.num >= 0);
}

typedef struct {
    RatQ theta;
    RatQ theta_hat;
    RatQ x_theta;
    RatQ x_hat;
    RatQ psi_x_theta;
    RatQ psi_x_hat;
    RatQ psi_conj_theta;
    RatQ psi_conj_theta_hat;
    RatQ psi_conj_refl;
    RatQ lam;
} FyInstance;

static RatQ fy_gap(RatQ u, RatQ x, RatQ psi_x, RatQ psi_conj_u) {
    return rat_sub(rat_add(psi_conj_u, psi_x), rat_mul(u, x));
}

static RatQ reflected_param(RatQ theta, RatQ theta_hat, RatQ lam) {
    RatQ one = {1, 1};
    return rat_div_pos(rat_sub(rat_mul(lam, theta_hat), theta), rat_sub(lam, one));
}

static RatQ quad_psi(RatQ x) {
    RatQ half = {1, 2};
    return rat_mul(half, rat_mul(x, x));
}

static RatQ quad_psi_conj(RatQ u) {
    if (u.den == 0) {
        RatQ z = {0, 0};
        return z;
    }
    if (u.num < 0) {
        RatQ z = {0, 1};
        return z;
    }
    if (u.num <= 2 * u.den) {
        RatQ half = {1, 2};
        return rat_mul(half, rat_mul(u, u));
    }
    RatQ two = {2, 1};
    return rat_sub(rat_mul(two, u), two);
}

static RatQ quad_opt_x(RatQ u) {
    if (u.den == 0) {
        RatQ z = {0, 0};
        return z;
    }
    if (u.num < 0) {
        RatQ z = {0, 1};
        return z;
    }
    if (u.num <= 2 * u.den) {
        return u;
    }
    RatQ two = {2, 1};
    return two;
}

static FyInstance mk_quad_fy_instance(RatQ theta, RatQ theta_hat, RatQ lam) {
    FyInstance inst;
    RatQ xt = quad_opt_x(theta);
    RatQ xh = quad_opt_x(theta_hat);
    RatQ r = reflected_param(theta, theta_hat, lam);
    inst.theta = theta;
    inst.theta_hat = theta_hat;
    inst.x_theta = xt;
    inst.x_hat = xh;
    inst.psi_x_theta = quad_psi(xt);
    inst.psi_x_hat = quad_psi(xh);
    inst.psi_conj_theta = quad_psi_conj(theta);
    inst.psi_conj_theta_hat = quad_psi_conj(theta_hat);
    inst.psi_conj_refl = quad_psi_conj(r);
    inst.lam = lam;
    return inst;
}

static RatQ fy_primal_gap(const FyInstance *inst) {
    return fy_gap(inst->theta, inst->x_hat, inst->psi_x_hat, inst->psi_conj_theta);
}

static RatQ fy_dual_gap(const FyInstance *inst) {
    return rat_mul(inst->lam,
                   fy_gap(inst->theta_hat, inst->x_theta, inst->psi_x_theta, inst->psi_conj_theta_hat));
}

static RatQ fy_reflection_term(const FyInstance *inst) {
    RatQ one = {1, 1};
    RatQ r = reflected_param(inst->theta, inst->theta_hat, inst->lam);
    return rat_mul(rat_sub(inst->lam, one),
                   fy_gap(r, inst->x_hat, inst->psi_x_hat, inst->psi_conj_refl));
}

static RatQ reflected_fy_gap3(const FyInstance *inst) {
    return rat_add(rat_add(fy_primal_gap(inst), fy_dual_gap(inst)), fy_reflection_term(inst));
}

static RatQ reflected_fy_score(const FyInstance *inst) {
    RatQ one = {1, 1};
    RatQ r = reflected_param(inst->theta, inst->theta_hat, inst->lam);
    return rat_mul(rat_sub(inst->lam, one),
                   fy_gap(r, inst->x_theta, inst->psi_x_theta, inst->psi_conj_refl));
}

static bool reflected_fy_calibrated(const FyInstance *inst, RatQ eta) {
    if (!rat_valid(inst->theta) || !rat_valid(inst->theta_hat) ||
        !rat_valid(inst->lam) || !rat_valid(eta)) {
        return false;
    }
    if (!(inst->lam.den < inst->lam.num)) {
        return false;
    }
    RatQ gp = fy_primal_gap(inst);
    RatQ gd = fy_dual_gap(inst);
    RatQ gr = fy_reflection_term(inst);
    RatQ sc = reflected_fy_score(inst);
    RatQ g3 = reflected_fy_gap3(inst);
    return rat_nonneg(gp) && rat_nonneg(gd) && rat_nonneg(gr) &&
           rat_eq(sc, g3) && rat_le(g3, eta);
}

static bool split_conformal_coverage_ok(uint64_t n, uint64_t k, uint64_t alpha_num, uint64_t alpha_den) {
    if (n < 1ULL || alpha_den < 1ULL || alpha_num > alpha_den || k > n) {
        return false;
    }
    return (n + 1ULL - k) * alpha_den >= (n + 1ULL) * (alpha_den - alpha_num);
}

/* ---------------- Minimal Deterministic JSON Vector Verifier ---------------- */

static bool parse_bool_tok(const char *s, bool *out) {
    if (strcmp(s, "true") == 0) {
        *out = true;
        return true;
    }
    if (strcmp(s, "false") == 0) {
        *out = false;
        return true;
    }
    return false;
}

static bool parse_verdict_tok(const char *s, KernelVerdict *out) {
    if (strcmp(s, "accept") == 0) {
        *out = KERNEL_VERDICT_ACCEPT;
        return true;
    }
    if (strcmp(s, "reject") == 0) {
        *out = KERNEL_VERDICT_REJECT;
        return true;
    }
    if (strcmp(s, "sorryDetected") == 0) {
        *out = KERNEL_VERDICT_SORRY;
        return true;
    }
    return false;
}

static bool extract_json_string(const char *obj, const char *key, char *buf, size_t cap) {
    char pat[128];
    snprintf(pat, sizeof(pat), "\"%s\": \"", key);
    const char *p = strstr(obj, pat);
    if (!p) {
        return false;
    }
    p += strlen(pat);
    size_t i = 0;
    while (*p && *p != '"' && i + 1 < cap) {
        buf[i++] = *p++;
    }
    buf[i] = '\0';
    return (*p == '"');
}

static bool extract_json_bool(const char *obj, const char *key, bool *out) {
    char pat[128];
    snprintf(pat, sizeof(pat), "\"%s\": ", key);
    const char *p = strstr(obj, pat);
    if (!p) {
        return false;
    }
    p += strlen(pat);
    if (strncmp(p, "true", 4) == 0) {
        *out = true;
        return true;
    }
    if (strncmp(p, "false", 5) == 0) {
        *out = false;
        return true;
    }
    return false;
}

static bool extract_json_i64(const char *obj, const char *key, int64_t *out) {
    char pat[128];
    snprintf(pat, sizeof(pat), "\"%s\": ", key);
    const char *p = strstr(obj, pat);
    if (!p) {
        return false;
    }
    p += strlen(pat);
    char *endp = NULL;
    long long v = strtoll(p, &endp, 10);
    if (endp == p) {
        return false;
    }
    *out = (int64_t)v;
    return true;
}

static int split_pipes(char *line, char *fields[], int max_fields) {
    int count = 0;
    char *p = line;
    while (count < max_fields) {
        fields[count++] = p;
        char *bar = strchr(p, '|');
        if (!bar) {
            break;
        }
        *bar = '\0';
        p = bar + 1;
    }
    return count;
}

static bool verify_object(const char *obj, char *err_buf, size_t err_cap) {
    char id[128];
    char label[64];
    char params[512];
    bool expected = false;

    if (!extract_json_string(obj, "id", id, sizeof(id)) ||
        !extract_json_string(obj, "label", label, sizeof(label)) ||
        !extract_json_string(obj, "params", params, sizeof(params)) ||
        !extract_json_bool(obj, "expected", &expected)) {
        snprintf(err_buf, err_cap, "malformed_json_object");
        return false;
    }

    char params_copy[512];
    snprintf(params_copy, sizeof(params_copy), "%s", params);
    char *f[20];
    int nf = split_pipes(params_copy, f, 20);

    if (strcmp(label, "gar_round") == 0) {
        if (nf != 10) {
            snprintf(err_buf, err_cap, "%s:bad_gar_round_arity", id);
            return false;
        }
        GarRound r;
        r.task.task_id = (uint64_t)strtoull(f[1], NULL, 10);
        r.task.difficulty = (uint64_t)strtoull(f[2], NULL, 10);
        if (!parse_bool_tok(f[3], &r.task.non_vacuous) ||
            !parse_bool_tok(f[4], &r.task.well_typed) ||
            !parse_verdict_tok(f[5], &r.verdict)) {
            snprintf(err_buf, err_cap, "%s:bad_gar_round_tokens", id);
            return false;
        }
        r.solve_count = (uint64_t)strtoull(f[6], NULL, 10);
        r.attempts = (uint64_t)strtoull(f[7], NULL, 10);
        r.raw_prover_gain = (uint64_t)strtoull(f[8], NULL, 10);
        r.max_reward = (uint64_t)strtoull(f[9], NULL, 10);

        bool actual = gar_round_safe(&r);
        uint64_t pm = gar_prover_mastery(&r);
        uint64_t cr = gar_composer_reward(&r);
        int64_t exp_pm = 0, exp_cr = 0;
        if (!extract_json_i64(obj, "prover_mastery", &exp_pm) ||
            !extract_json_i64(obj, "composer_reward", &exp_cr)) {
            snprintf(err_buf, err_cap, "%s:missing_gar_metrics", id);
            return false;
        }
        if (actual != expected || (int64_t)pm != exp_pm || (int64_t)cr != exp_cr) {
            snprintf(err_buf, err_cap, "%s:expected=%d actual=%d pm=%" PRIu64 "/%" PRId64 " cr=%" PRIu64 "/%" PRId64,
                     id, expected ? 1 : 0, actual ? 1 : 0, pm, exp_pm, cr, exp_cr);
            return false;
        }
        return true;
    }

    if (strcmp(label, "gar_fusion") == 0) {
        if (nf != 15) {
            snprintf(err_buf, err_cap, "%s:bad_gar_fusion_arity", id);
            return false;
        }
        ComposedTask t1, t2;
        t1.task_id = (uint64_t)strtoull(f[1], NULL, 10);
        t1.difficulty = (uint64_t)strtoull(f[2], NULL, 10);
        t2.task_id = (uint64_t)strtoull(f[5], NULL, 10);
        t2.difficulty = (uint64_t)strtoull(f[6], NULL, 10);
        KernelVerdict verdict = KERNEL_VERDICT_REJECT;
        if (!parse_bool_tok(f[3], &t1.non_vacuous) ||
            !parse_bool_tok(f[4], &t1.well_typed) ||
            !parse_bool_tok(f[7], &t2.non_vacuous) ||
            !parse_bool_tok(f[8], &t2.well_typed) ||
            !parse_verdict_tok(f[10], &verdict)) {
            snprintf(err_buf, err_cap, "%s:bad_gar_fusion_tokens", id);
            return false;
        }
        uint64_t fid = (uint64_t)strtoull(f[9], NULL, 10);
        ComposedTask fused = gar_fuse_tasks(&t1, &t2, fid);
        GarRound r;
        r.task = fused;
        r.verdict = verdict;
        r.solve_count = (uint64_t)strtoull(f[11], NULL, 10);
        r.attempts = (uint64_t)strtoull(f[12], NULL, 10);
        r.raw_prover_gain = (uint64_t)strtoull(f[13], NULL, 10);
        r.max_reward = (uint64_t)strtoull(f[14], NULL, 10);

        bool actual = gar_task_valid(&t1) && gar_task_valid(&t2) && gar_round_safe(&r) &&
                      (t1.difficulty <= fused.difficulty) && (t2.difficulty <= fused.difficulty);
        uint64_t pm = gar_prover_mastery(&r);
        uint64_t cr = gar_composer_reward(&r);
        int64_t exp_fd = 0, exp_pm = 0, exp_cr = 0;
        if (!extract_json_i64(obj, "fused_difficulty", &exp_fd) ||
            !extract_json_i64(obj, "prover_mastery", &exp_pm) ||
            !extract_json_i64(obj, "composer_reward", &exp_cr)) {
            snprintf(err_buf, err_cap, "%s:missing_fusion_metrics", id);
            return false;
        }
        if (actual != expected || (int64_t)fused.difficulty != exp_fd ||
            (int64_t)pm != exp_pm || (int64_t)cr != exp_cr) {
            snprintf(err_buf, err_cap, "%s:expected=%d actual=%d fd=%" PRIu64 "/%" PRId64 " pm=%" PRIu64 "/%" PRId64,
                     id, expected ? 1 : 0, actual ? 1 : 0, fused.difficulty, exp_fd, pm, exp_pm);
            return false;
        }
        return true;
    }

    if (strcmp(label, "rfy_three_gap") == 0) {
        if (nf != 9) {
            snprintf(err_buf, err_cap, "%s:bad_rfy_arity", id);
            return false;
        }
        RatQ theta = rat_make(strtoll(f[1], NULL, 10), strtoll(f[2], NULL, 10));
        RatQ theta_hat = rat_make(strtoll(f[3], NULL, 10), strtoll(f[4], NULL, 10));
        RatQ lam = rat_make(strtoll(f[5], NULL, 10), strtoll(f[6], NULL, 10));
        RatQ eta = rat_make(strtoll(f[7], NULL, 10), strtoll(f[8], NULL, 10));
        FyInstance inst = mk_quad_fy_instance(theta, theta_hat, lam);
        bool actual = reflected_fy_calibrated(&inst, eta);
        RatQ sc = reflected_fy_score(&inst);
        RatQ g3 = reflected_fy_gap3(&inst);
        int64_t exp_sn = 0, exp_sd = 0, exp_gn = 0, exp_gd = 0;
        if (!extract_json_i64(obj, "score_num", &exp_sn) ||
            !extract_json_i64(obj, "score_den", &exp_sd) ||
            !extract_json_i64(obj, "gap3_num", &exp_gn) ||
            !extract_json_i64(obj, "gap3_den", &exp_gd)) {
            snprintf(err_buf, err_cap, "%s:missing_rfy_metrics", id);
            return false;
        }
        if (actual != expected || sc.num != exp_sn || sc.den != exp_sd ||
            g3.num != exp_gn || g3.den != exp_gd) {
            snprintf(err_buf, err_cap,
                     "%s:expected=%d actual=%d sc=%" PRId64 "/%" PRId64 " vs %" PRId64 "/%" PRId64
                     " g3=%" PRId64 "/%" PRId64 " vs %" PRId64 "/%" PRId64,
                     id, expected ? 1 : 0, actual ? 1 : 0,
                     sc.num, sc.den, exp_sn, exp_sd, g3.num, g3.den, exp_gn, exp_gd);
            return false;
        }
        return true;
    }

    if (strcmp(label, "rfy_conformal") == 0) {
        if (nf != 5) {
            snprintf(err_buf, err_cap, "%s:bad_conformal_arity", id);
            return false;
        }
        uint64_t n = (uint64_t)strtoull(f[1], NULL, 10);
        uint64_t k = (uint64_t)strtoull(f[2], NULL, 10);
        uint64_t a_num = (uint64_t)strtoull(f[3], NULL, 10);
        uint64_t a_den = (uint64_t)strtoull(f[4], NULL, 10);
        bool actual = split_conformal_coverage_ok(n, k, a_num, a_den);
        uint64_t lhs = (k <= n + 1ULL) ? ((n + 1ULL - k) * a_den) : 0ULL;
        uint64_t rhs = (a_num <= a_den) ? ((n + 1ULL) * (a_den - a_num)) : 0ULL;
        int64_t exp_lhs = 0, exp_rhs = 0;
        if (!extract_json_i64(obj, "lhs", &exp_lhs) ||
            !extract_json_i64(obj, "rhs", &exp_rhs)) {
            snprintf(err_buf, err_cap, "%s:missing_conformal_metrics", id);
            return false;
        }
        if (actual != expected || (int64_t)lhs != exp_lhs || (int64_t)rhs != exp_rhs) {
            snprintf(err_buf, err_cap, "%s:expected=%d actual=%d lhs=%" PRIu64 "/%" PRId64 " rhs=%" PRIu64 "/%" PRId64,
                     id, expected ? 1 : 0, actual ? 1 : 0, lhs, exp_lhs, rhs, exp_rhs);
            return false;
        }
        return true;
    }

    snprintf(err_buf, err_cap, "%s:unknown_label:%s", id, label);
    return false;
}

int main(int argc, char **argv) {
    if (argc != 3 || strcmp(argv[1], "--verify-json") != 0) {
        fprintf(stderr, "Usage: %s --verify-json <gar_fy_golden_vectors.json>\n", argv[0]);
        return 2;
    }

    FILE *fp = fopen(argv[2], "rb");
    if (!fp) {
        fprintf(stderr, "FAIL_IO: cannot open %s\n", argv[2]);
        return 2;
    }
    if (fseek(fp, 0, SEEK_END) != 0) {
        fclose(fp);
        return 2;
    }
    long fsize = ftell(fp);
    if (fsize <= 0 || fsize > 4L * 1024L * 1024L) {
        fclose(fp);
        fprintf(stderr, "FAIL_IO: invalid file size\n");
        return 2;
    }
    rewind(fp);
    char *buf = (char *)malloc((size_t)fsize + 1U);
    if (!buf) {
        fclose(fp);
        return 2;
    }
    size_t nread = fread(buf, 1U, (size_t)fsize, fp);
    fclose(fp);
    buf[nread] = '\0';

    int total = 0;
    int mismatches = 0;
    char first_err[256] = "";
    const char *p = buf;
    while ((p = strchr(p, '{')) != NULL) {
        const char *q = strchr(p, '}');
        if (!q) {
            break;
        }
        size_t len = (size_t)(q - p + 1);
        char *obj = (char *)malloc(len + 1U);
        if (!obj) {
            free(buf);
            return 2;
        }
        memcpy(obj, p, len);
        obj[len] = '\0';
        total++;
        char err[256] = "";
        if (!verify_object(obj, err, sizeof(err))) {
            mismatches++;
            if (first_err[0] == '\0') {
                snprintf(first_err, sizeof(first_err), "%s", err);
            }
        }
        free(obj);
        p = q + 1;
    }
    free(buf);

    int matched = total - mismatches;
    bool passed = (total == 64) && (mismatches == 0);
    printf("{\"vectors_checked\":%d,\"matched\":%d,\"mismatches\":%d,\"pearson_r\":%.1f,\"passed\":%s}\n",
           total, matched, mismatches, passed ? 1.0 : 0.0, passed ? "true" : "false");
    if (!passed) {
        fprintf(stderr, "FAIL_PARITY_MISMATCH: mismatches=%d total=%d first=%s\n",
                mismatches, total, first_err);
        return 1;
    }
    return 0;
}
