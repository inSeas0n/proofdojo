/*
 * pcek_sandbox.c — Real Linux C11 memfd_seal + seccomp-BPF ASan+UBSan Sandbox for ProofDojo PCEK
 *
 * Zero external libraries beyond standard Linux/POSIX/seccomp kernel headers.
 * Compiles cleanly under:
 *   clang -std=c11 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined
 *
 * Modes:
 *   --self-test     Run live kernel memfd_seal (0xF + EPERM post-seal write), live forked
 *                   prctl(PR_SET_NO_NEW_PRIVS) + seccomp-BPF (SYS_socket + SYS_execve -> EPERM),
 *                   FIPS 180-4 SHA-256 / PCEK_V1\0 domain hash verification, and Pillar 53
 *                   OS/SHA-256 parity vectors; emit structured JSON.
 *   --eval-vectors  Evaluate the 8 deterministic Pillar 53 OS/SHA-256 parity vectors and
 *                   emit bit-exact JSON verdicts matching Lean / Rust / WASM.
 */

#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/audit.h>
#include <linux/filter.h>
#include <linux/seccomp.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/socket.h>
#include <sys/syscall.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

#if defined(__x86_64__)
#define PCEK_AUDIT_ARCH AUDIT_ARCH_X86_64
#elif defined(__aarch64__)
#define PCEK_AUDIT_ARCH AUDIT_ARCH_AARCH64
#else
#error "Unsupported Linux architecture for seccomp-BPF filter"
#endif

/* ==================== FIPS 180-4 SHA-256 + PCEK_V1\0 Domain Hash ==================== */

typedef struct {
    uint32_t state[8];
    uint8_t buf[64];
    size_t buf_len;
    uint64_t total_bytes;
} Sha256Ctx;

static const uint32_t SHA256_H0[8] = {
    0x6a09e667U, 0xbb67ae85U, 0x3c6ef372U, 0xa54ff53aU,
    0x510e527fU, 0x9b05688cU, 0x1f83d9abU, 0x5be0cd19U,
};

static const uint32_t SHA256_K[64] = {
    0x428a2f98U, 0x71374491U, 0xb5c0fbcfU, 0xe9b5dba5U,
    0x3956c25bU, 0x59f111f1U, 0x923f82a4U, 0xab1c5ed5U,
    0xd807aa98U, 0x12835b01U, 0x243185beU, 0x550c7dc3U,
    0x72be5d74U, 0x80deb1feU, 0x9bdc06a7U, 0xc19bf174U,
    0xe49b69c1U, 0xefbe4786U, 0x0fc19dc6U, 0x240ca1ccU,
    0x2de92c6fU, 0x4a7484aaU, 0x5cb0a9dcU, 0x76f988daU,
    0x983e5152U, 0xa831c66dU, 0xb00327c8U, 0xbf597fc7U,
    0xc6e00bf3U, 0xd5a79147U, 0x06ca6351U, 0x14292967U,
    0x27b70a85U, 0x2e1b2138U, 0x4d2c6dfcU, 0x53380d13U,
    0x650a7354U, 0x766a0abbU, 0x81c2c92eU, 0x92722c85U,
    0xa2bfe8a1U, 0xa81a664bU, 0xc24b8b70U, 0xc76c51a3U,
    0xd192e819U, 0xd6990624U, 0xf40e3585U, 0x106aa070U,
    0x19a4c116U, 0x1e376c08U, 0x2748774cU, 0x34b0bcb5U,
    0x391c0cb3U, 0x4ed8aa4aU, 0x5b9cca4fU, 0x682e6ff3U,
    0x748f82eeU, 0x78a5636fU, 0x84c87814U, 0x8cc70208U,
    0x90befffaU, 0xa4506cebU, 0xbef9a3f7U, 0xc67178f2U,
};

static uint32_t rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32U - n));
}

static void sha256_compress(uint32_t state[8], const uint8_t block[64]) {
    uint32_t w[64];
    for (size_t i = 0; i < 16; i++) {
        w[i] = ((uint32_t)block[4 * i] << 24) |
               ((uint32_t)block[4 * i + 1] << 16) |
               ((uint32_t)block[4 * i + 2] << 8) |
               ((uint32_t)block[4 * i + 3]);
    }
    for (size_t i = 16; i < 64; i++) {
        uint32_t s0 = rotr32(w[i - 15], 7U) ^ rotr32(w[i - 15], 18U) ^ (w[i - 15] >> 3);
        uint32_t s1 = rotr32(w[i - 2], 17U) ^ rotr32(w[i - 2], 19U) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }

    uint32_t a = state[0];
    uint32_t b = state[1];
    uint32_t c = state[2];
    uint32_t d = state[3];
    uint32_t e = state[4];
    uint32_t f = state[5];
    uint32_t g = state[6];
    uint32_t h = state[7];

    for (size_t i = 0; i < 64; i++) {
        uint32_t s1 = rotr32(e, 6U) ^ rotr32(e, 11U) ^ rotr32(e, 25U);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t temp1 = h + s1 + ch + SHA256_K[i] + w[i];
        uint32_t s0 = rotr32(a, 2U) ^ rotr32(a, 13U) ^ rotr32(a, 22U);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t temp2 = s0 + maj;

        h = g;
        g = f;
        f = e;
        e = d + temp1;
        d = c;
        c = b;
        b = a;
        a = temp1 + temp2;
    }

    state[0] += a;
    state[1] += b;
    state[2] += c;
    state[3] += d;
    state[4] += e;
    state[5] += f;
    state[6] += g;
    state[7] += h;
}

static void sha256_init(Sha256Ctx *ctx) {
    memcpy(ctx->state, SHA256_H0, sizeof(SHA256_H0));
    memset(ctx->buf, 0, sizeof(ctx->buf));
    ctx->buf_len = 0;
    ctx->total_bytes = 0;
}

static void sha256_update(Sha256Ctx *ctx, const uint8_t *data, size_t len) {
    ctx->total_bytes += (uint64_t)len;
    size_t off = 0;
    if (ctx->buf_len > 0) {
        size_t take = 64 - ctx->buf_len;
        if (take > len) {
            take = len;
        }
        memcpy(ctx->buf + ctx->buf_len, data, take);
        ctx->buf_len += take;
        off += take;
        if (ctx->buf_len == 64) {
            sha256_compress(ctx->state, ctx->buf);
            ctx->buf_len = 0;
        }
    }
    while (off + 64 <= len) {
        sha256_compress(ctx->state, data + off);
        off += 64;
    }
    if (off < len) {
        size_t rem = len - off;
        memcpy(ctx->buf, data + off, rem);
        ctx->buf_len = rem;
    }
}

static void sha256_final(Sha256Ctx *ctx, uint8_t out[32]) {
    uint64_t total_bits = ctx->total_bytes * 8ULL;
    ctx->buf[ctx->buf_len++] = 0x80U;
    if (ctx->buf_len > 56) {
        memset(ctx->buf + ctx->buf_len, 0, 64 - ctx->buf_len);
        sha256_compress(ctx->state, ctx->buf);
        ctx->buf_len = 0;
    }
    memset(ctx->buf + ctx->buf_len, 0, 56 - ctx->buf_len);
    for (size_t i = 0; i < 8; i++) {
        ctx->buf[56 + i] = (uint8_t)((total_bits >> (56U - 8U * (uint32_t)i)) & 0xffU);
    }
    sha256_compress(ctx->state, ctx->buf);
    for (size_t i = 0; i < 8; i++) {
        out[4 * i] = (uint8_t)((ctx->state[i] >> 24) & 0xffU);
        out[4 * i + 1] = (uint8_t)((ctx->state[i] >> 16) & 0xffU);
        out[4 * i + 2] = (uint8_t)((ctx->state[i] >> 8) & 0xffU);
        out[4 * i + 3] = (uint8_t)(ctx->state[i] & 0xffU);
    }
}

static void sha256_bytes(const uint8_t *data, size_t len, uint8_t out[32]) {
    Sha256Ctx ctx;
    sha256_init(&ctx);
    sha256_update(&ctx, data, len);
    sha256_final(&ctx, out);
}

static void pcek_domain_hash(const uint8_t *data, size_t len, uint8_t out[32]) {
    static const uint8_t prefix[8] = {'P', 'C', 'E', 'K', '_', 'V', '1', '\0'};
    Sha256Ctx ctx;
    sha256_init(&ctx);
    sha256_update(&ctx, prefix, sizeof(prefix));
    sha256_update(&ctx, data, len);
    sha256_final(&ctx, out);
}

static void bytes_to_hex(const uint8_t *src, size_t len, char *dst) {
    static const char HEX[16] = "0123456789abcdef";
    for (size_t i = 0; i < len; i++) {
        dst[2 * i] = HEX[(src[i] >> 4) & 0x0fU];
        dst[2 * i + 1] = HEX[src[i] & 0x0fU];
    }
    dst[2 * len] = '\0';
}

/* ==================== Pillar 53 Bit-Exact OS Sandbox Gate ==================== */

static uint32_t effective_cap_mask(uint32_t parent_cap, uint32_t child_cap) {
    return (parent_cap & 0xFFU) & (child_cap & 0xFFU);
}

static bool os_sandbox_admit(
    uint32_t seals,
    uint32_t parent_cap,
    uint32_t child_cap,
    uint32_t req_cap,
    bool no_new_privs,
    bool seccomp_enabled,
    bool denied_syscalls_blocked,
    bool sealed_write_denied
) {
    uint32_t eff = effective_cap_mask(parent_cap, child_cap);
    return ((seals & 0xFU) == 0xFU) &&
           (((req_cap & ~eff) & 0xFFU) == 0U) &&
           no_new_privs &&
           seccomp_enabled &&
           denied_syscalls_blocked &&
           sealed_write_denied;
}

/* ==================== Live Linux Kernel memfd_seal + seccomp-BPF Probes ==================== */

typedef struct {
    bool memfd_created;
    bool digest_verified;
    uint32_t got_seals;
    bool seals_0xf_ok;
    bool sealed_write_denied;
    char payload_sha256_hex[65];
    char payload_domain_hex[65];
} MemfdProbeResult;

static MemfdProbeResult run_memfd_seal_probe(void) {
    MemfdProbeResult r;
    memset(&r, 0, sizeof(r));

    const uint8_t payload[] = "PCEK_VERIFIED_CODE_IMAGE_V1";
    const size_t payload_len = sizeof(payload) - 1U;

    int fd = memfd_create("pcek_code_image", MFD_CLOEXEC | MFD_ALLOW_SEALING);
    if (fd < 0) {
        return r;
    }
    r.memfd_created = true;

    ssize_t wr = write(fd, payload, payload_len);
    if (wr != (ssize_t)payload_len) {
        close(fd);
        return r;
    }

    if (lseek(fd, 0, SEEK_SET) != 0) {
        close(fd);
        return r;
    }

    uint8_t readback[64];
    memset(readback, 0, sizeof(readback));
    ssize_t rd = read(fd, readback, payload_len);
    if (rd != (ssize_t)payload_len) {
        close(fd);
        return r;
    }

    uint8_t direct_sha[32];
    uint8_t readback_sha[32];
    uint8_t direct_dom[32];
    uint8_t readback_dom[32];
    sha256_bytes(payload, payload_len, direct_sha);
    sha256_bytes(readback, payload_len, readback_sha);
    pcek_domain_hash(payload, payload_len, direct_dom);
    pcek_domain_hash(readback, payload_len, readback_dom);

    bytes_to_hex(readback_sha, 32, r.payload_sha256_hex);
    bytes_to_hex(readback_dom, 32, r.payload_domain_hex);
    r.digest_verified = (memcmp(direct_sha, readback_sha, 32) == 0) &&
                        (memcmp(direct_dom, readback_dom, 32) == 0) &&
                        (memcmp(direct_sha, direct_dom, 32) != 0);

    int want_seals = F_SEAL_SEAL | F_SEAL_SHRINK | F_SEAL_GROW | F_SEAL_WRITE;
    if (fcntl(fd, F_ADD_SEALS, want_seals) != 0) {
        close(fd);
        return r;
    }

    int got_seals = fcntl(fd, F_GET_SEALS);
    if (got_seals < 0) {
        close(fd);
        return r;
    }
    r.got_seals = (uint32_t)got_seals;
    r.seals_0xf_ok = ((r.got_seals & 0xFU) == 0xFU);

    /* Post-seal write MUST fail with EPERM */
    errno = 0;
    const uint8_t tamper = 0x58U;
    ssize_t post_wr = write(fd, &tamper, 1);
    r.sealed_write_denied = (post_wr < 0) && (errno == EPERM);

    close(fd);
    return r;
}

typedef struct {
    bool no_new_privs_ok;
    bool seccomp_installed;
    bool socket_denied_eperm;
    bool execve_denied_eperm;
    bool denied_syscalls_blocked;
} SeccompProbeResult;

static SeccompProbeResult run_seccomp_bpf_probe(void) {
    SeccompProbeResult r;
    memset(&r, 0, sizeof(r));

    pid_t pid = fork();
    if (pid < 0) {
        return r;
    }

    if (pid == 0) {
        if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0) {
            _exit(11);
        }
        if (prctl(PR_GET_NO_NEW_PRIVS, 0, 0, 0, 0) != 1) {
            _exit(12);
        }

        struct sock_filter filter[] = {
            /* 0: Load architecture */
            BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, arch)),
            /* 1: Require native architecture, else EPERM */
            BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, PCEK_AUDIT_ARCH, 1, 0),
            BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | (EPERM & SECCOMP_RET_DATA)),
            /* 3: Load syscall number */
            BPF_STMT(BPF_LD | BPF_W | BPF_ABS, (uint32_t)offsetof(struct seccomp_data, nr)),
            /* 4: Deny SYS_socket with EPERM */
            BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_socket, 0, 1),
            BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | (EPERM & SECCOMP_RET_DATA)),
            /* 6: Deny SYS_execve with EPERM */
            BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_execve, 0, 1),
            BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | (EPERM & SECCOMP_RET_DATA)),
            /* 8: Allow remaining syscalls */
            BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),
        };

        struct sock_fprog prog;
        prog.len = (unsigned short)(sizeof(filter) / sizeof(filter[0]));
        prog.filter = filter;

        if (prctl(PR_SET_SECCOMP, SECCOMP_MODE_FILTER, &prog) != 0) {
            _exit(13);
        }

        /* Probe 1: socket(AF_INET, SOCK_STREAM, 0) must return -1 with errno == EPERM */
        errno = 0;
        int sfd = socket(AF_INET, SOCK_STREAM, 0);
        if (sfd >= 0 || errno != EPERM) {
            if (sfd >= 0) {
                close(sfd);
            }
            _exit(21);
        }

        /* Probe 2: execve("/bin/true", ...) must return -1 with errno == EPERM */
        errno = 0;
        char bin_path[] = "/bin/true";
        char *argv_probe[] = {bin_path, NULL};
        char *envp_probe[] = {NULL};
        int er = execve(bin_path, argv_probe, envp_probe);
        if (er >= 0 || errno != EPERM) {
            _exit(22);
        }

        _exit(0);
    }

    int status = 0;
    if (waitpid(pid, &status, 0) < 0) {
        return r;
    }

    if (WIFEXITED(status) && WEXITSTATUS(status) == 0) {
        r.no_new_privs_ok = true;
        r.seccomp_installed = true;
        r.socket_denied_eperm = true;
        r.execve_denied_eperm = true;
        r.denied_syscalls_blocked = true;
    }
    return r;
}

/* ==================== 8 Pillar 53 OS + SHA-256 Parity Vectors ==================== */

typedef struct {
    const char *id;
    const char *kind;
    bool expected;
    bool actual;
} ParityRow;

static size_t evaluate_8_parity_vectors(ParityRow rows[8]) {
    size_t matched = 0;

    /* 0..5: Six Pillar 53 os_sandbox_admit parity cases (2 accept + 4 reject) */
    rows[0].id = "pcek-os-01-accept-canonical";
    rows[0].kind = "os_sandbox_admit";
    rows[0].expected = true;
    rows[0].actual = os_sandbox_admit(15U, 7U, 5U, 5U, true, true, true, true);

    rows[1].id = "pcek-os-02-accept-exact-attenuated";
    rows[1].kind = "os_sandbox_admit";
    rows[1].expected = true;
    rows[1].actual = os_sandbox_admit(0x0FU, 0xFFU, 0x55U, 0x11U, true, true, true, true);

    rows[2].id = "pcek-os-03-reject-unsealed-memfd";
    rows[2].kind = "os_sandbox_admit";
    rows[2].expected = false;
    rows[2].actual = os_sandbox_admit(7U, 7U, 5U, 5U, true, true, true, true);

    rows[3].id = "pcek-os-04-reject-cap-escalation";
    rows[3].kind = "os_sandbox_admit";
    rows[3].expected = false;
    rows[3].actual = os_sandbox_admit(15U, 7U, 5U, 7U, true, true, true, true);

    rows[4].id = "pcek-os-05-reject-no-seccomp";
    rows[4].kind = "os_sandbox_admit";
    rows[4].expected = false;
    rows[4].actual = os_sandbox_admit(15U, 7U, 5U, 5U, true, false, true, true);

    rows[5].id = "pcek-os-06-reject-sealed-write-allowed";
    rows[5].kind = "os_sandbox_admit";
    rows[5].expected = false;
    rows[5].actual = os_sandbox_admit(15U, 7U, 5U, 5U, true, true, true, false);

    /* 6..7: Two FIPS 180-4 SHA-256 + PCEK_V1\0 domain hash parity cases */
    uint8_t digest[32];
    char hex[65];

    sha256_bytes((const uint8_t *)"abc", 3U, digest);
    bytes_to_hex(digest, 32U, hex);
    rows[6].id = "pcek-sha-07-fips180-4-abc";
    rows[6].kind = "sha256_fips180_4";
    rows[6].expected = true;
    rows[6].actual =
        (strcmp(hex, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad") == 0);

    uint8_t dom_digest[32];
    uint8_t explicit_digest[32];
    pcek_domain_hash((const uint8_t *)"abc", 3U, dom_digest);
    static const uint8_t prefixed[11] = {'P', 'C', 'E', 'K', '_', 'V', '1', '\0', 'a', 'b', 'c'};
    sha256_bytes(prefixed, sizeof(prefixed), explicit_digest);
    rows[7].id = "pcek-sha-08-domain-pcek-v1-abc";
    rows[7].kind = "pcek_domain_hash";
    rows[7].expected = true;
    rows[7].actual =
        (memcmp(dom_digest, explicit_digest, 32U) == 0) &&
        (memcmp(dom_digest, digest, 32U) != 0);

    for (size_t i = 0; i < 8; i++) {
        if (rows[i].actual == rows[i].expected) {
            matched++;
        }
    }
    return matched;
}

static bool verify_nist_sha256_vectors(void) {
    uint8_t d[32];
    char hex[65];

    sha256_bytes((const uint8_t *)"", 0U, d);
    bytes_to_hex(d, 32U, hex);
    if (strcmp(hex, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855") != 0) {
        return false;
    }

    sha256_bytes((const uint8_t *)"abc", 3U, d);
    bytes_to_hex(d, 32U, hex);
    if (strcmp(hex, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad") != 0) {
        return false;
    }

    const char *v448 = "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq";
    sha256_bytes((const uint8_t *)v448, strlen(v448), d);
    bytes_to_hex(d, 32U, hex);
    if (strcmp(hex, "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1") != 0) {
        return false;
    }
    return true;
}

static int run_self_test(void) {
    bool sha_nist_ok = verify_nist_sha256_vectors();
    MemfdProbeResult m = run_memfd_seal_probe();
    SeccompProbeResult s = run_seccomp_bpf_probe();

    bool live_gate_admit = os_sandbox_admit(
        m.got_seals,
        0x0FU,
        0x07U,
        0x05U,
        s.no_new_privs_ok,
        s.seccomp_installed,
        s.denied_syscalls_blocked,
        m.sealed_write_denied
    );

    ParityRow rows[8];
    size_t matched = evaluate_8_parity_vectors(rows);
    bool parity_ok = (matched == 8U);

    bool all_passed = sha_nist_ok && m.memfd_created && m.digest_verified && m.seals_0xf_ok &&
                      m.sealed_write_denied && s.no_new_privs_ok && s.seccomp_installed &&
                      s.socket_denied_eperm && s.execve_denied_eperm &&
                      s.denied_syscalls_blocked && live_gate_admit && parity_ok;

    printf(
        "{\"tool\":\"pcek_sandbox\",\"mode\":\"self-test\","
        "\"sha256_nist_fips180_4\":%s,"
        "\"memfd_created\":%s,"
        "\"memfd_digest_verified\":%s,"
        "\"memfd_seals_hex\":\"0x%x\","
        "\"memfd_seals_0xf_ok\":%s,"
        "\"sealed_write_denied\":%s,"
        "\"no_new_privs\":%s,"
        "\"seccomp_enabled\":%s,"
        "\"socket_denied_eperm\":%s,"
        "\"execve_denied_eperm\":%s,"
        "\"denied_syscalls_blocked\":%s,"
        "\"os_sandbox_admit_live\":%s,"
        "\"payload_sha256\":\"%s\","
        "\"payload_domain_sha256\":\"%s\","
        "\"parity_vectors_matched\":%zu,"
        "\"parity_vectors_total\":8,"
        "\"passed\":%s}\n",
        sha_nist_ok ? "true" : "false",
        m.memfd_created ? "true" : "false",
        m.digest_verified ? "true" : "false",
        m.got_seals,
        m.seals_0xf_ok ? "true" : "false",
        m.sealed_write_denied ? "true" : "false",
        s.no_new_privs_ok ? "true" : "false",
        s.seccomp_installed ? "true" : "false",
        s.socket_denied_eperm ? "true" : "false",
        s.execve_denied_eperm ? "true" : "false",
        s.denied_syscalls_blocked ? "true" : "false",
        live_gate_admit ? "true" : "false",
        m.payload_sha256_hex,
        m.payload_domain_hex,
        matched,
        all_passed ? "true" : "false"
    );

    return all_passed ? 0 : 1;
}

static int run_eval_vectors(void) {
    ParityRow rows[8];
    size_t matched = evaluate_8_parity_vectors(rows);
    bool passed = (matched == 8U);

    printf("{\"tool\":\"pcek_sandbox\",\"mode\":\"eval-vectors\",\"checked\":8,\"matched\":%zu,\"passed\":%s,\"vectors\":[",
           matched, passed ? "true" : "false");
    for (size_t i = 0; i < 8; i++) {
        printf("%s{\"id\":\"%s\",\"kind\":\"%s\",\"expected\":%s,\"actual\":%s}",
               (i > 0) ? "," : "",
               rows[i].id,
               rows[i].kind,
               rows[i].expected ? "true" : "false",
               rows[i].actual ? "true" : "false");
    }
    printf("]}\n");
    return passed ? 0 : 1;
}

int main(int argc, char **argv) {
    if (argc == 2 && strcmp(argv[1], "--self-test") == 0) {
        return run_self_test();
    }
    if (argc == 2 && strcmp(argv[1], "--eval-vectors") == 0) {
        return run_eval_vectors();
    }
    fprintf(stderr, "Usage: %s <--self-test | --eval-vectors>\n", argv[0]);
    return 2;
}
