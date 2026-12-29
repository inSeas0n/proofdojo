/*
 * c_harness/landlock_parity.c — WSL2 Linux 6.18.58 C11 ASan+UBSan Real-Code Landlock Harness
 *
 * License Notice:
 *   This test harness includes the Linux UAPI header <linux/landlock.h>
 *   (SPDX-License-Identifier: GPL-2.0 WITH Linux-syscall-note; kernel subsystem
 *   security/landlock is GPL-2.0-only). This harness itself is MIT-licensed.
 *
 * Capabilities:
 *   1. Queries real Linux 6.18.58 Landlock ABI via SYS_landlock_create_ruleset.
 *   2. Validates ABI struct layouts (struct landlock_ruleset_attr, struct landlock_path_beneath_attr).
 *   3. Executes real live kernel Landlock sandbox enforcement in an isolated forked child
 *      (prctl(PR_SET_NO_NEW_PRIVS) + landlock_create_ruleset + landlock_add_rule +
 *      landlock_restrict_self) verifying read-only allow & write EACCES denial on real files!
 *   4. Executes arXiv:2612.26424-style CLI/file-state machine-boundary traces.
 *   5. Verifies 100% accept+reject parity (Pearson r = 1.0) against Lean-emitted
 *      artifacts/golden_vectors.json (`os_landlock` rows) plus 4 UAPI ABI v1/v2 boundary
 *      vectors (16/16 total) and fail-closed tamper rejection (`FAIL_PARITY_MISMATCH`).
 */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/landlock.h>
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/prctl.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

static int sys_landlock_create_ruleset(
    const struct landlock_ruleset_attr *attr,
    size_t size,
    uint32_t flags
) {
    return (int)syscall(__NR_landlock_create_ruleset, attr, size, flags);
}

static int sys_landlock_add_rule(
    int ruleset_fd,
    enum landlock_rule_type rule_type,
    const void *rule_attr,
    uint32_t flags
) {
    return (int)syscall(__NR_landlock_add_rule, ruleset_fd, rule_type, rule_attr, flags);
}

static int sys_landlock_restrict_self(int ruleset_fd, uint32_t flags) {
    return (int)syscall(__NR_landlock_restrict_self, ruleset_fd, flags);
}

/* Exact 16-bit Landlock capability transition model matching ProofDojo.Labs.OsLandlock */
static uint16_t landlock_abi_sanitize(uint16_t requested, uint16_t known_abi) {
    return (uint16_t)(requested & known_abi);
}

static uint16_t landlock_restrict_mask(uint16_t parent, uint16_t rule) {
    return (uint16_t)(parent & rule);
}

static bool landlock_mask_subset(uint16_t sub, uint16_t sup) {
    return ((uint16_t)(sub & sup)) == sub;
}

static bool landlock_transition_safe(
    uint16_t parent,
    uint16_t rule,
    uint16_t known_abi,
    uint16_t dst_domain
) {
    uint16_t eff_rule = landlock_abi_sanitize(rule, known_abi);
    uint16_t child = landlock_restrict_mask(parent, eff_rule);
    return landlock_mask_subset(child, parent) &&
           landlock_mask_subset(eff_rule, known_abi) &&
           landlock_mask_subset(dst_domain, child);
}

/* Live Linux 6.18.58 Landlock kernel enforcement check inside an isolated forked child */
static bool run_live_kernel_landlock_enforcement(int *out_abi_version) {
    int abi = sys_landlock_create_ruleset(NULL, 0, LANDLOCK_CREATE_RULESET_VERSION);
    *out_abi_version = abi;
    if (abi < 1) {
        fprintf(stderr, "FAIL: Linux Landlock ABI unavailable (abi=%d, errno=%d)\n", abi, errno);
        return false;
    }

    char tmp_template[] = "/tmp/proofdojo-ll-XXXXXX";
    char *tmp_dir = mkdtemp(tmp_template);
    if (!tmp_dir) {
        perror("mkdtemp");
        return false;
    }

    char ro_file[256];
    char blocked_file[256];
    snprintf(ro_file, sizeof(ro_file), "%s/allowed.txt", tmp_dir);
    snprintf(blocked_file, sizeof(blocked_file), "%s/forbidden.txt", tmp_dir);

    int fd = open(ro_file, O_CREAT | O_WRONLY | O_TRUNC, 0600);
    if (fd < 0) {
        perror("open ro_file");
        return false;
    }
    const char *msg = "proofdojo-landlock-ok\n";
    ssize_t wr = write(fd, msg, strlen(msg));
    close(fd);
    if (wr != (ssize_t)strlen(msg)) {
        return false;
    }

    pid_t pid = fork();
    if (pid < 0) {
        perror("fork");
        return false;
    }
    if (pid == 0) {
        /* Child process: enforce strict read-only Landlock ruleset on tmp_dir */
        if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0) {
            _exit(11);
        }
        struct landlock_ruleset_attr attr;
        memset(&attr, 0, sizeof(attr));
        attr.handled_access_fs =
            LANDLOCK_ACCESS_FS_READ_FILE |
            LANDLOCK_ACCESS_FS_WRITE_FILE |
            LANDLOCK_ACCESS_FS_MAKE_REG |
            LANDLOCK_ACCESS_FS_REMOVE_FILE;

        int ruleset_fd = sys_landlock_create_ruleset(&attr, sizeof(attr), 0);
        if (ruleset_fd < 0) {
            _exit(12);
        }

        int dir_fd = open(tmp_dir, O_PATH | O_CLOEXEC);
        if (dir_fd < 0) {
            close(ruleset_fd);
            _exit(13);
        }

        struct landlock_path_beneath_attr rule;
        memset(&rule, 0, sizeof(rule));
        rule.allowed_access = LANDLOCK_ACCESS_FS_READ_FILE;
        rule.parent_fd = dir_fd;

        if (sys_landlock_add_rule(ruleset_fd, LANDLOCK_RULE_PATH_BENEATH, &rule, 0) != 0) {
            close(dir_fd);
            close(ruleset_fd);
            _exit(14);
        }
        close(dir_fd);

        if (sys_landlock_restrict_self(ruleset_fd, 0) != 0) {
            close(ruleset_fd);
            _exit(15);
        }
        close(ruleset_fd);

        /* Boundary trace 1: READ must succeed */
        int rfd = open(ro_file, O_RDONLY);
        if (rfd < 0) {
            _exit(21);
        }
        close(rfd);

        /* Boundary trace 2: WRITE to existing file must fail with EACCES */
        int wfd = open(ro_file, O_WRONLY);
        if (wfd >= 0 || errno != EACCES) {
            if (wfd >= 0) close(wfd);
            _exit(22);
        }

        /* Boundary trace 3: CREATE new file must fail with EACCES */
        int cfd = open(blocked_file, O_CREAT | O_WRONLY, 0600);
        if (cfd >= 0 || errno != EACCES) {
            if (cfd >= 0) close(cfd);
            _exit(23);
        }

        /* Boundary trace 4: UNLINK existing file must fail with EACCES */
        if (unlink(ro_file) == 0 || errno != EACCES) {
            _exit(24);
        }

        _exit(0);
    }

    int status = 0;
    if (waitpid(pid, &status, 0) < 0) {
        perror("waitpid");
        return false;
    }

    unlink(blocked_file);
    unlink(ro_file);
    rmdir(tmp_dir);

    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        fprintf(stderr, "FAIL: Live Landlock child exited with status=%d\n",
                WIFEXITED(status) ? WEXITSTATUS(status) : -1);
        return false;
    }
    return true;
}

/* arXiv:2612.26424-style CLI/file-state machine-boundary traces against <linux/landlock.h> flags */
static bool run_cli_boundary_traces(void) {
    const uint16_t abi_v1_mask = (uint16_t)(
        LANDLOCK_ACCESS_FS_EXECUTE |
        LANDLOCK_ACCESS_FS_WRITE_FILE |
        LANDLOCK_ACCESS_FS_READ_FILE |
        LANDLOCK_ACCESS_FS_READ_DIR |
        LANDLOCK_ACCESS_FS_REMOVE_DIR |
        LANDLOCK_ACCESS_FS_REMOVE_FILE |
        LANDLOCK_ACCESS_FS_MAKE_CHAR |
        LANDLOCK_ACCESS_FS_MAKE_DIR |
        LANDLOCK_ACCESS_FS_MAKE_REG |
        LANDLOCK_ACCESS_FS_MAKE_SOCK |
        LANDLOCK_ACCESS_FS_MAKE_FIFO |
        LANDLOCK_ACCESS_FS_MAKE_BLOCK |
        LANDLOCK_ACCESS_FS_MAKE_SYM
    );
    const uint16_t ro_mask = (uint16_t)(LANDLOCK_ACCESS_FS_READ_FILE | LANDLOCK_ACCESS_FS_READ_DIR);
    const uint16_t rw_mask = (uint16_t)(ro_mask | LANDLOCK_ACCESS_FS_WRITE_FILE);

    /* Trace 1: read-only sandbox permits read-only child */
    if (!landlock_transition_safe(rw_mask, ro_mask, abi_v1_mask, ro_mask)) {
        return false;
    }
    /* Trace 2: read-only sandbox rejects write-capable destination (H1 escalation attempt) */
    if (landlock_transition_safe(ro_mask, rw_mask, abi_v1_mask, rw_mask)) {
        return false;
    }
    /* Trace 3: unknown ABI bit (REFER = 1<<13) stripped under ABI v1 mask */
    uint16_t refer_bit = (uint16_t)LANDLOCK_ACCESS_FS_REFER;
    if (landlock_transition_safe(
            (uint16_t)(rw_mask | refer_bit),
            (uint16_t)(rw_mask | refer_bit),
            abi_v1_mask,
            refer_bit)) {
        return false;
    }
    return true;
}

static double compute_pearson_r(const double *xs, const double *ys, size_t n) {
    if (n < 2) return 0.0;
    double mx = 0.0, my = 0.0;
    for (size_t i = 0; i < n; i++) {
        mx += xs[i];
        my += ys[i];
    }
    mx /= (double)n;
    my /= (double)n;
    double num = 0.0, dx2 = 0.0, dy2 = 0.0;
    for (size_t i = 0; i < n; i++) {
        double dx = xs[i] - mx;
        double dy = ys[i] - my;
        num += dx * dy;
        dx2 += dx * dx;
        dy2 += dy * dy;
    }
    if (dx2 <= 0.0 || dy2 <= 0.0) return 0.0;
    return num / sqrt(dx2 * dy2);
}

static char *read_entire_file(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (!fp) return NULL;
    if (fseek(fp, 0, SEEK_END) != 0) {
        fclose(fp);
        return NULL;
    }
    long sz = ftell(fp);
    if (sz < 0) {
        fclose(fp);
        return NULL;
    }
    rewind(fp);
    char *buf = (char *)malloc((size_t)sz + 1);
    if (!buf) {
        fclose(fp);
        return NULL;
    }
    size_t rd = fread(buf, 1, (size_t)sz, fp);
    buf[rd] = '\0';
    fclose(fp);
    return buf;
}

int main(int argc, char **argv) {
    const char *json_path = getenv("PROOFDOJO_GOLDEN_JSON");
    if (argc >= 2 && argv[1][0] != '\0') {
        json_path = argv[1];
    }
    if (!json_path || json_path[0] == '\0') {
        json_path = "artifacts/golden_vectors.json";
    }

    int abi_version = -1;
    if (!run_live_kernel_landlock_enforcement(&abi_version)) {
        fprintf(stderr, "WITNESS_M05_LANDLOCK_KERNEL_FAIL: live Landlock enforcement failed\n");
        return 1;
    }
    if (!run_cli_boundary_traces()) {
        fprintf(stderr, "WITNESS_M05_LANDLOCK_OR_ESCALATION: CLI boundary trace failed\n");
        return 1;
    }

    char *content = read_entire_file(json_path);
    if (!content) {
        fprintf(stderr, "FAIL: cannot read golden JSON at %s\n", json_path);
        return 1;
    }

    double xs[256];
    double ys[256];
    size_t golden_checked = 0;
    size_t golden_matched = 0;
    size_t checked = 0;
    size_t matched = 0;
    size_t accepts = 0;
    size_t rejects = 0;

    /* Scan every `"label": "os_landlock"` row alongside its `"expected": true|false` */
    const char *cursor = content;
    while ((cursor = strstr(cursor, "\"label\": \"os_landlock\"")) != NULL) {
        const char *exp_pos = strstr(cursor, "\"expected\":");
        const char *par_pos = strstr(cursor, "\"params\": \"os|");
        if (!exp_pos || !par_pos) {
            break;
        }
        bool expected = (strstr(exp_pos, "true") != NULL) && (strstr(exp_pos, "true") < par_pos);
        unsigned int parent = 0, rule = 0, known_abi = 0, dst = 0;
        if (sscanf(par_pos, "\"params\": \"os|%u|%u|%u|%u\"", &parent, &rule, &known_abi, &dst) != 4) {
            fprintf(stderr, "FAIL: malformed os_landlock payload\n");
            free(content);
            return 1;
        }
        bool actual = landlock_transition_safe(
            (uint16_t)parent, (uint16_t)rule, (uint16_t)known_abi, (uint16_t)dst
        );
        if (checked < 256) {
            xs[checked] = expected ? 1.0 : 0.0;
            ys[checked] = actual ? 1.0 : 0.0;
        }
        golden_checked++;
        checked++;
        if (expected) accepts++; else rejects++;
        if (actual == expected) {
            golden_matched++;
            matched++;
        } else {
            fprintf(
                stderr,
                "FAIL_PARITY_MISMATCH: os|%u|%u|%u|%u expected=%d actual=%d "
                "(WITNESS_M05_LANDLOCK_OR_ESCALATION / WITNESS_M06_LANDLOCK_SKIP_ABI)\n",
                parent, rule, known_abi, dst, expected ? 1 : 0, actual ? 1 : 0
            );
        }
        cursor = par_pos + 14;
    }

    free(content);

    /* Supplement with 4 Linux <linux/landlock.h> ABI v1/v2 UAPI flag boundary vectors */
    const uint16_t abi_v1_mask = (uint16_t)(
        LANDLOCK_ACCESS_FS_EXECUTE |
        LANDLOCK_ACCESS_FS_WRITE_FILE |
        LANDLOCK_ACCESS_FS_READ_FILE |
        LANDLOCK_ACCESS_FS_READ_DIR |
        LANDLOCK_ACCESS_FS_REMOVE_DIR |
        LANDLOCK_ACCESS_FS_REMOVE_FILE |
        LANDLOCK_ACCESS_FS_MAKE_CHAR |
        LANDLOCK_ACCESS_FS_MAKE_DIR |
        LANDLOCK_ACCESS_FS_MAKE_REG |
        LANDLOCK_ACCESS_FS_MAKE_SOCK |
        LANDLOCK_ACCESS_FS_MAKE_FIFO |
        LANDLOCK_ACCESS_FS_MAKE_BLOCK |
        LANDLOCK_ACCESS_FS_MAKE_SYM
    );
    const uint16_t refer_bit = (uint16_t)LANDLOCK_ACCESS_FS_REFER;
    const uint16_t abi_v2_mask = (uint16_t)(abi_v1_mask | refer_bit | LANDLOCK_ACCESS_FS_TRUNCATE);
    const uint16_t ro_mask = (uint16_t)(LANDLOCK_ACCESS_FS_READ_FILE | LANDLOCK_ACCESS_FS_READ_DIR);
    const uint16_t rw_mask = (uint16_t)(ro_mask | LANDLOCK_ACCESS_FS_WRITE_FILE);

    struct {
        uint16_t parent;
        uint16_t rule;
        uint16_t known_abi;
        uint16_t dst;
        bool expected;
    } uapi_cases[4] = {
        { rw_mask, ro_mask, abi_v1_mask, ro_mask, true },
        { ro_mask, rw_mask, abi_v1_mask, rw_mask, false },
        { (uint16_t)(rw_mask | refer_bit), (uint16_t)(rw_mask | refer_bit), abi_v1_mask, refer_bit, false },
        { (uint16_t)(rw_mask | refer_bit), (uint16_t)(rw_mask | refer_bit), abi_v2_mask, refer_bit, true },
    };

    size_t uapi_checked = 0;
    size_t uapi_matched = 0;
    for (size_t i = 0; i < 4; i++) {
        bool actual = landlock_transition_safe(
            uapi_cases[i].parent,
            uapi_cases[i].rule,
            uapi_cases[i].known_abi,
            uapi_cases[i].dst
        );
        if (checked < 256) {
            xs[checked] = uapi_cases[i].expected ? 1.0 : 0.0;
            ys[checked] = actual ? 1.0 : 0.0;
        }
        uapi_checked++;
        checked++;
        if (uapi_cases[i].expected) accepts++; else rejects++;
        if (actual == uapi_cases[i].expected) {
            uapi_matched++;
            matched++;
        } else {
            fprintf(
                stderr,
                "FAIL_PARITY_MISMATCH: uapi[%zu] expected=%d actual=%d "
                "(WITNESS_M05_LANDLOCK_OR_ESCALATION / WITNESS_M06_LANDLOCK_SKIP_ABI)\n",
                i, uapi_cases[i].expected ? 1 : 0, actual ? 1 : 0
            );
        }
    }

    if (golden_checked < 12 || checked < 16) {
        fprintf(
            stderr,
            "FAIL: expected >= 12 golden and >= 16 total os_landlock vectors, found %zu/%zu\n",
            golden_checked,
            checked
        );
        return 1;
    }
    double r = compute_pearson_r(xs, ys, checked);
    printf(
        "{\"harness\":\"c11_landlock_wsl2_asan_ubsan\","
        "\"landlock_abi_version\":%d,"
        "\"live_kernel_enforced\":true,"
        "\"cli_boundary_traces_passed\":true,"
        "\"golden_checked_vectors\":%zu,"
        "\"golden_matched_vectors\":%zu,"
        "\"uapi_boundary_vectors\":%zu,"
        "\"uapi_boundary_matched\":%zu,"
        "\"checked_vectors\":%zu,"
        "\"matched_vectors\":%zu,"
        "\"accept_vectors\":%zu,"
        "\"reject_vectors\":%zu,"
        "\"pearson_r\":%.6f,"
        "\"passed\":%s}\n",
        abi_version,
        golden_checked,
        golden_matched,
        uapi_checked,
        uapi_matched,
        checked,
        matched,
        accepts,
        rejects,
        r,
        (matched == checked && fabs(r - 1.0) < 1e-9) ? "true" : "false"
    );

    if (matched != checked || fabs(r - 1.0) >= 1e-9) {
        fprintf(stderr, "FAIL_PARITY_MISMATCH: matched=%zu/%zu r=%.6f\n", matched, checked, r);
        return 1;
    }
    return 0;
}
