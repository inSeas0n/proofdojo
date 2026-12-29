/*
 * pcek_sandbox.c — Triple-Jailed Linux C11 8-Opcode Bytecode VM Sandbox for ProofDojo PCEK
 *
 * Zero external libraries beyond standard Linux/POSIX/Landlock/seccomp kernel headers.
 * Compiles cleanly under:
 *   clang-18 -std=c11 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined -fno-omit-frame-pointer
 *
 * Architecture:
 *   1. Packs canonical 8-opcode bytecode (`prog1 -> 42 (10 steps)`, `prog2 -> 184 (8 steps)`)
 *      into `memfd_create("pcek_bytecode", MFD_CLOEXEC | MFD_ALLOW_SEALING)`.
 *   2. Verifies FIPS 180-4 SHA-256 + `PCEK_V1\0` domain digest over readback bytes.
 *   3. Seals `memfd` with `F_ADD_SEALS(0xF)` and proves live `EPERM` on:
 *        - `write()`, `ftruncate()`, AND `fcntl(fd, F_ADD_SEALS, ...)`.
 *   4. Maps sealed bytecode read-only via `mmap(NULL, len, PROT_READ, MAP_PRIVATE, fd, 0)`.
 *   5. Forks a child restricted by ALL THREE Linux kernel jails before executing the VM:
 *        (a) `prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0)`,
 *        (b) Landlock (`landlock_create_ruleset` with zero allowed FS paths +
 *            `landlock_restrict_self`, proving live `openat("/etc/hostname", O_RDONLY)`
 *            fails with `EACCES`/`EPERM`),
 *        (c) `SECCOMP_MODE_FILTER` (`BPF` checking `AUDIT_ARCH_X86_64` / native arch and
 *            returning `SECCOMP_RET_ERRNO | EPERM` on `SYS_socket`, `SYS_execve`, `SYS_ptrace`,
 *            proving live `socket()`, `execve()`, and `ptrace()` fail with `EPERM`).
 *   6. Executes `prog1`, `prog2`, `zero_fuel`, and `low_fuel` inside the triple-jailed child
 *      and streams deterministic outputs over an IPC pipe back to the parent.
 *
 * Modes:
 *   --self-test     Run full live memfd + triple-jail + VM execution + parity audit; emit JSON.
 *   --eval-vectors  Evaluate deterministic Pillar 53 OS, SHA-256, VM, and Triple-Jail vectors.
 */

#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/audit.h>
#include <linux/filter.h>
#include <linux/landlock.h>
#include <linux/seccomp.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/ptrace.h>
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

static int sys_landlock_create_ruleset(
    const struct landlock_ruleset_attr *attr,
    size_t size,
    uint32_t flags
) {
    return (int)syscall(__NR_landlock_create_ruleset, attr, size, flags);
}

static int sys_landlock_restrict_self(int ruleset_fd, uint32_t flags) {
    return (int)syscall(__NR_landlock_restrict_self, ruleset_fd, flags);
}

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

/* ==================== Pillar 53 8-Opcode Fuel-Bounded Bytecode VM ==================== */

#define PCEK_VM_MAX_STACK 64U
#define PCEK_OP_PUSH 0x01U
#define PCEK_OP_ADD  0x02U
#define PCEK_OP_SUB  0x03U
#define PCEK_OP_MUL  0x04U
#define PCEK_OP_XOR  0x05U
#define PCEK_OP_DUP  0x06U
#define PCEK_OP_SWAP 0x07U
#define PCEK_OP_HALT 0x08U

typedef enum {
    PCEK_VM_OK = 0,
    PCEK_VM_OUT_OF_FUEL = 1,
    PCEK_VM_STACK_UNDERFLOW = 2,
    PCEK_VM_STACK_OVERFLOW = 3,
    PCEK_VM_INVALID_PC = 4,
    PCEK_VM_INVALID_OPCODE = 5
} PcekVmStatus;

typedef struct {
    uint32_t status;
    uint32_t steps;
    uint64_t val;
} PcekVmOutcome;

typedef struct {
    uint8_t op;
    uint64_t imm;
} PcekDecodedOp;

static uint64_t read_u64_le(const uint8_t *p) {
    return ((uint64_t)p[0]) |
           ((uint64_t)p[1] << 8) |
           ((uint64_t)p[2] << 16) |
           ((uint64_t)p[3] << 24) |
           ((uint64_t)p[4] << 32) |
           ((uint64_t)p[5] << 40) |
           ((uint64_t)p[6] << 48) |
           ((uint64_t)p[7] << 56);
}

static PcekVmOutcome pcek_vm_exec_bytecode(const uint8_t *code, size_t code_len, uint32_t fuel) {
    PcekVmOutcome out;
    out.status = PCEK_VM_INVALID_OPCODE;
    out.steps = 0U;
    out.val = 0ULL;

    PcekDecodedOp ops[256];
    size_t op_count = 0U;
    size_t i = 0U;
    while (i < code_len) {
        if (op_count >= 256U) {
            return out;
        }
        uint8_t opcode = code[i];
        if (opcode == PCEK_OP_PUSH) {
            if (i + 9U > code_len) {
                return out;
            }
            ops[op_count].op = PCEK_OP_PUSH;
            ops[op_count].imm = read_u64_le(code + i + 1U);
            op_count++;
            i += 9U;
        } else if (opcode >= PCEK_OP_ADD && opcode <= PCEK_OP_HALT) {
            ops[op_count].op = opcode;
            ops[op_count].imm = 0ULL;
            op_count++;
            i += 1U;
        } else {
            return out;
        }
    }

    uint64_t stack[PCEK_VM_MAX_STACK];
    memset(stack, 0, sizeof(stack));
    size_t sp = 0U;
    size_t pc = 0U;
    uint32_t rem = fuel;
    uint32_t steps = 0U;

    for (;;) {
        if (rem == 0U) {
            out.status = PCEK_VM_OUT_OF_FUEL;
            out.steps = steps;
            out.val = 0ULL;
            return out;
        }
        rem--;
        if (pc >= op_count) {
            out.status = PCEK_VM_INVALID_PC;
            out.steps = steps;
            out.val = 0ULL;
            return out;
        }
        PcekDecodedOp cur = ops[pc];
        switch (cur.op) {
            case PCEK_OP_PUSH:
                if (sp >= PCEK_VM_MAX_STACK) {
                    out.status = PCEK_VM_STACK_OVERFLOW;
                    out.steps = steps;
                    return out;
                }
                stack[sp++] = cur.imm;
                pc++;
                steps++;
                break;
            case PCEK_OP_ADD:
                if (sp < 2U) {
                    out.status = PCEK_VM_STACK_UNDERFLOW;
                    out.steps = steps;
                    return out;
                }
                stack[sp - 2U] = stack[sp - 2U] + stack[sp - 1U];
                sp--;
                pc++;
                steps++;
                break;
            case PCEK_OP_SUB:
                if (sp < 2U) {
                    out.status = PCEK_VM_STACK_UNDERFLOW;
                    out.steps = steps;
                    return out;
                }
                stack[sp - 2U] = stack[sp - 2U] - stack[sp - 1U];
                sp--;
                pc++;
                steps++;
                break;
            case PCEK_OP_MUL:
                if (sp < 2U) {
                    out.status = PCEK_VM_STACK_UNDERFLOW;
                    out.steps = steps;
                    return out;
                }
                stack[sp - 2U] = stack[sp - 2U] * stack[sp - 1U];
                sp--;
                pc++;
                steps++;
                break;
            case PCEK_OP_XOR:
                if (sp < 2U) {
                    out.status = PCEK_VM_STACK_UNDERFLOW;
                    out.steps = steps;
                    return out;
                }
                stack[sp - 2U] = stack[sp - 2U] ^ stack[sp - 1U];
                sp--;
                pc++;
                steps++;
                break;
            case PCEK_OP_DUP:
                if (sp < 1U) {
                    out.status = PCEK_VM_STACK_UNDERFLOW;
                    out.steps = steps;
                    return out;
                }
                if (sp >= PCEK_VM_MAX_STACK) {
                    out.status = PCEK_VM_STACK_OVERFLOW;
                    out.steps = steps;
                    return out;
                }
                stack[sp] = stack[sp - 1U];
                sp++;
                pc++;
                steps++;
                break;
            case PCEK_OP_SWAP: {
                if (sp < 2U) {
                    out.status = PCEK_VM_STACK_UNDERFLOW;
                    out.steps = steps;
                    return out;
                }
                uint64_t tmp = stack[sp - 1U];
                stack[sp - 1U] = stack[sp - 2U];
                stack[sp - 2U] = tmp;
                pc++;
                steps++;
                break;
            }
            case PCEK_OP_HALT:
                if (sp < 1U) {
                    out.status = PCEK_VM_STACK_UNDERFLOW;
                    out.steps = steps;
                    return out;
                }
                out.status = PCEK_VM_OK;
                out.steps = steps + 1U;
                out.val = stack[sp - 1U];
                return out;
            default:
                out.status = PCEK_VM_INVALID_OPCODE;
                out.steps = steps;
                return out;
        }
    }
}

/* Canonical VM Program 1: [push 7, push 6, mul, push 11, add, dup, xor, push 42, add, halt] -> 42 (10 steps) */
static const uint8_t CANONICAL_PROG1_CODE[42] = {
    0x01, 7, 0, 0, 0, 0, 0, 0, 0,
    0x01, 6, 0, 0, 0, 0, 0, 0, 0,
    0x04,
    0x01, 11, 0, 0, 0, 0, 0, 0, 0,
    0x02,
    0x06,
    0x05,
    0x01, 42, 0, 0, 0, 0, 0, 0, 0,
    0x02,
    0x08
};

/* Canonical VM Program 2: [push 100, push 37, sub, push 3, mul, push 5, xor, halt] -> 184 (8 steps) */
static const uint8_t CANONICAL_PROG2_CODE[40] = {
    0x01, 100, 0, 0, 0, 0, 0, 0, 0,
    0x01, 37, 0, 0, 0, 0, 0, 0, 0,
    0x03,
    0x01, 3, 0, 0, 0, 0, 0, 0, 0,
    0x04,
    0x01, 5, 0, 0, 0, 0, 0, 0, 0,
    0x05,
    0x08
};

/* ==================== Pillar 53 Bit-Exact OS Sandbox & Triple-Jail Gates ==================== */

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

static bool os_triple_jail_admit(
    uint32_t seals,
    uint32_t parent_cap,
    uint32_t child_cap,
    uint32_t req_cap,
    bool no_new_privs,
    bool seccomp_enabled,
    bool denied_syscalls_blocked,
    bool sealed_write_denied,
    bool landlock_fs_restricted,
    bool sealed_code_mmap_read_only
) {
    return os_sandbox_admit(
               seals,
               parent_cap,
               child_cap,
               req_cap,
               no_new_privs,
               seccomp_enabled,
               denied_syscalls_blocked,
               sealed_write_denied
           ) &&
           landlock_fs_restricted &&
           sealed_code_mmap_read_only;
}

/* ==================== Live memfd_seal (0xF) + Read-Only mmap + Triple-Jail Child ==================== */

typedef struct {
    bool no_new_privs_ok;
    bool landlock_restricted;
    bool landlock_hostname_denied;
    bool seccomp_installed;
    bool socket_denied_eperm;
    bool execve_denied_eperm;
    bool ptrace_denied_eperm;
    bool denied_syscalls_blocked;
    PcekVmOutcome prog1;
    PcekVmOutcome prog2;
    PcekVmOutcome zero_fuel;
    PcekVmOutcome low_fuel;
} TripleJailChildResult;

typedef struct {
    bool memfd_created;
    bool digest_verified;
    uint32_t got_seals;
    bool seals_0xf_ok;
    bool sealed_write_denied;
    bool sealed_ftruncate_denied;
    bool sealed_add_seals_denied;
    bool sealed_mmap_ro_ok;
    int landlock_abi_version;
    char payload_sha256_hex[65];
    char payload_domain_hex[65];
    TripleJailChildResult child;
} LiveTripleJailAudit;

static LiveTripleJailAudit run_live_triple_jail_vm_audit(void) {
    LiveTripleJailAudit r;
    memset(&r, 0, sizeof(r));
    r.landlock_abi_version = sys_landlock_create_ruleset(NULL, 0, LANDLOCK_CREATE_RULESET_VERSION);

    uint8_t bundle[sizeof(CANONICAL_PROG1_CODE) + sizeof(CANONICAL_PROG2_CODE)];
    memcpy(bundle, CANONICAL_PROG1_CODE, sizeof(CANONICAL_PROG1_CODE));
    memcpy(bundle + sizeof(CANONICAL_PROG1_CODE), CANONICAL_PROG2_CODE, sizeof(CANONICAL_PROG2_CODE));
    const size_t total_len = sizeof(bundle);

    int fd = memfd_create("pcek_bytecode", MFD_CLOEXEC | MFD_ALLOW_SEALING);
    if (fd < 0) {
        return r;
    }
    r.memfd_created = true;

    ssize_t wr = write(fd, bundle, total_len);
    if (wr != (ssize_t)total_len) {
        close(fd);
        return r;
    }
    if (lseek(fd, 0, SEEK_SET) != 0) {
        close(fd);
        return r;
    }

    uint8_t readback[128];
    memset(readback, 0, sizeof(readback));
    ssize_t rd = read(fd, readback, total_len);
    if (rd != (ssize_t)total_len) {
        close(fd);
        return r;
    }

    uint8_t direct_sha[32];
    uint8_t readback_sha[32];
    uint8_t direct_dom[32];
    uint8_t readback_dom[32];
    sha256_bytes(bundle, total_len, direct_sha);
    sha256_bytes(readback, total_len, readback_sha);
    pcek_domain_hash(bundle, total_len, direct_dom);
    pcek_domain_hash(readback, total_len, readback_dom);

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

    /* Post-seal mutation 1: write() MUST fail with EPERM */
    errno = 0;
    const uint8_t tamper = 0x58U;
    ssize_t post_wr = write(fd, &tamper, 1);
    r.sealed_write_denied = (post_wr < 0) && (errno == EPERM);

    /* Post-seal mutation 2: ftruncate() MUST fail with EPERM */
    errno = 0;
    int post_tr = ftruncate(fd, 0);
    r.sealed_ftruncate_denied = (post_tr < 0) && (errno == EPERM);

    /* Post-seal mutation 3: F_ADD_SEALS MUST fail with EPERM (F_SEAL_SEAL latched) */
    errno = 0;
    int post_seal = fcntl(fd, F_ADD_SEALS, F_SEAL_WRITE);
    r.sealed_add_seals_denied = (post_seal < 0) && (errno == EPERM);

    /* Map sealed bytecode strictly PROT_READ, MAP_PRIVATE */
    void *mapped = mmap(NULL, total_len, PROT_READ, MAP_PRIVATE, fd, 0);
    if (mapped == MAP_FAILED) {
        close(fd);
        return r;
    }
    r.sealed_mmap_ro_ok = (memcmp(mapped, bundle, total_len) == 0);

    int ipc[2];
    if (pipe(ipc) != 0) {
        munmap(mapped, total_len);
        close(fd);
        return r;
    }

    pid_t pid = fork();
    if (pid < 0) {
        close(ipc[0]);
        close(ipc[1]);
        munmap(mapped, total_len);
        close(fd);
        return r;
    }

    if (pid == 0) {
        close(ipc[0]);
        TripleJailChildResult cr;
        memset(&cr, 0, sizeof(cr));

        /* Jail 1: PR_SET_NO_NEW_PRIVS */
        if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0) {
            _exit(11);
        }
        if (prctl(PR_GET_NO_NEW_PRIVS, 0, 0, 0, 0) != 1) {
            _exit(12);
        }
        cr.no_new_privs_ok = true;

        /* Jail 2: Landlock with zero allowed filesystem paths */
        struct landlock_ruleset_attr attr;
        memset(&attr, 0, sizeof(attr));
        attr.handled_access_fs =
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
            LANDLOCK_ACCESS_FS_MAKE_SYM;

        int ruleset_fd = sys_landlock_create_ruleset(&attr, sizeof(attr), 0);
        if (ruleset_fd < 0) {
            _exit(13);
        }
        if (sys_landlock_restrict_self(ruleset_fd, 0) != 0) {
            close(ruleset_fd);
            _exit(14);
        }
        close(ruleset_fd);
        cr.landlock_restricted = true;

        /* Live Landlock probe: openat("/etc/hostname", O_RDONLY) MUST fail with EACCES or EPERM */
        errno = 0;
        int hfd = openat(AT_FDCWD, "/etc/hostname", O_RDONLY);
        if (hfd >= 0 || (errno != EACCES && errno != EPERM)) {
            if (hfd >= 0) {
                close(hfd);
            }
            _exit(15);
        }
        cr.landlock_hostname_denied = true;

        /* Jail 3: SECCOMP_MODE_FILTER denying SYS_socket, SYS_execve, and SYS_ptrace with EPERM */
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
            /* 8: Deny SYS_ptrace with EPERM */
            BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, __NR_ptrace, 0, 1),
            BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | (EPERM & SECCOMP_RET_DATA)),
            /* 10: Allow remaining syscalls */
            BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),
        };

        struct sock_fprog prog;
        prog.len = (unsigned short)(sizeof(filter) / sizeof(filter[0]));
        prog.filter = filter;

        if (prctl(PR_SET_SECCOMP, SECCOMP_MODE_FILTER, &prog) != 0) {
            _exit(16);
        }
        cr.seccomp_installed = true;

        /* Seccomp probe 1: socket(AF_INET, SOCK_STREAM, 0) MUST return -1 with errno == EPERM */
        errno = 0;
        int sfd = socket(AF_INET, SOCK_STREAM, 0);
        if (sfd >= 0 || errno != EPERM) {
            if (sfd >= 0) {
                close(sfd);
            }
            _exit(21);
        }
        cr.socket_denied_eperm = true;

        /* Seccomp probe 2: execve("/bin/true", ...) MUST return -1 with errno == EPERM */
        errno = 0;
        char bin_path[] = "/bin/true";
        char *argv_probe[] = {bin_path, NULL};
        char *envp_probe[] = {NULL};
        int er = execve(bin_path, argv_probe, envp_probe);
        if (er >= 0 || errno != EPERM) {
            _exit(22);
        }
        cr.execve_denied_eperm = true;

        /* Seccomp probe 3: ptrace(PTRACE_TRACEME, ...) MUST return -1 with errno == EPERM */
        errno = 0;
        long pr = ptrace(PTRACE_TRACEME, 0, NULL, NULL);
        if (pr >= 0 || errno != EPERM) {
            _exit(23);
        }
        cr.ptrace_denied_eperm = true;
        cr.denied_syscalls_blocked = true;

        /* Execute real sealed bytecode from PROT_READ mmap() inside the triple-jailed child! */
        const uint8_t *ro_code = (const uint8_t *)mapped;
        const uint8_t *ro_prog1 = ro_code;
        const uint8_t *ro_prog2 = ro_code + sizeof(CANONICAL_PROG1_CODE);

        cr.prog1 = pcek_vm_exec_bytecode(ro_prog1, sizeof(CANONICAL_PROG1_CODE), 32U);
        cr.prog2 = pcek_vm_exec_bytecode(ro_prog2, sizeof(CANONICAL_PROG2_CODE), 32U);
        cr.zero_fuel = pcek_vm_exec_bytecode(ro_prog1, sizeof(CANONICAL_PROG1_CODE), 0U);
        cr.low_fuel = pcek_vm_exec_bytecode(ro_prog2, sizeof(CANONICAL_PROG2_CODE), 3U);

        ssize_t nwr = write(ipc[1], &cr, sizeof(cr));
        close(ipc[1]);
        _exit((nwr == (ssize_t)sizeof(cr)) ? 0 : 30);
    }

    close(ipc[1]);
    TripleJailChildResult cr;
    memset(&cr, 0, sizeof(cr));
    ssize_t nrd = read(ipc[0], &cr, sizeof(cr));
    close(ipc[0]);

    int status = 0;
    if (waitpid(pid, &status, 0) >= 0 && WIFEXITED(status) && WEXITSTATUS(status) == 0 &&
        nrd == (ssize_t)sizeof(cr)) {
        r.child = cr;
    }

    munmap(mapped, total_len);
    close(fd);
    return r;
}

/* ==================== 15 Pillar 53 OS + SHA-256 + VM + Triple-Jail Parity Vectors ==================== */

typedef struct {
    const char *id;
    const char *kind;
    bool expected;
    bool actual;
} ParityRow;

#define PCEK_PARITY_ROW_COUNT 15U

static size_t evaluate_parity_vectors(ParityRow rows[PCEK_PARITY_ROW_COUNT]) {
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

    /* 8..11: Four 8-opcode fuel-bounded bytecode VM parity vectors */
    PcekVmOutcome v1 = pcek_vm_exec_bytecode(CANONICAL_PROG1_CODE, sizeof(CANONICAL_PROG1_CODE), 32U);
    PcekVmOutcome v2 = pcek_vm_exec_bytecode(CANONICAL_PROG2_CODE, sizeof(CANONICAL_PROG2_CODE), 32U);
    PcekVmOutcome v3 = pcek_vm_exec_bytecode(CANONICAL_PROG1_CODE, sizeof(CANONICAL_PROG1_CODE), 0U);
    PcekVmOutcome v4 = pcek_vm_exec_bytecode(CANONICAL_PROG2_CODE, sizeof(CANONICAL_PROG2_CODE), 3U);

    rows[8].id = "pcek-vm-01-accept-prog1-42";
    rows[8].kind = "pcek_vm_cases";
    rows[8].expected = true;
    rows[8].actual = (v1.status == PCEK_VM_OK) && (v1.val == 42ULL) && (v1.steps == 10U);

    rows[9].id = "pcek-vm-02-accept-prog2-184";
    rows[9].kind = "pcek_vm_cases";
    rows[9].expected = true;
    rows[9].actual = (v2.status == PCEK_VM_OK) && (v2.val == 184ULL) && (v2.steps == 8U);

    rows[10].id = "pcek-vm-03-reject-zero-fuel";
    rows[10].kind = "pcek_vm_cases";
    rows[10].expected = false;
    rows[10].actual = (v3.status == PCEK_VM_OK) && (v3.val == 42ULL) && (v3.steps == 10U);

    rows[11].id = "pcek-vm-04-reject-low-fuel-prog2";
    rows[11].kind = "pcek_vm_cases";
    rows[11].expected = false;
    rows[11].actual = (v4.status == PCEK_VM_OK) && (v4.val == 184ULL) && (v4.steps == 8U);

    /* 12..14: Three OS Triple-Jail parity vectors */
    rows[12].id = "pcek-tj-01-accept-canonical";
    rows[12].kind = "pcek_triplejail";
    rows[12].expected = true;
    rows[12].actual = os_triple_jail_admit(15U, 7U, 5U, 5U, true, true, true, true, true, true);

    rows[13].id = "pcek-tj-02-reject-no-landlock";
    rows[13].kind = "pcek_triplejail";
    rows[13].expected = false;
    rows[13].actual = os_triple_jail_admit(15U, 7U, 5U, 5U, true, true, true, true, false, true);

    rows[14].id = "pcek-tj-03-reject-rw-mmap";
    rows[14].kind = "pcek_triplejail";
    rows[14].expected = false;
    rows[14].actual = os_triple_jail_admit(15U, 7U, 5U, 5U, true, true, true, true, true, false);

    for (size_t i = 0; i < PCEK_PARITY_ROW_COUNT; i++) {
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
    LiveTripleJailAudit a = run_live_triple_jail_vm_audit();

    bool live_gate_admit = os_sandbox_admit(
        a.got_seals,
        0x0FU,
        0x07U,
        0x05U,
        a.child.no_new_privs_ok,
        a.child.seccomp_installed,
        a.child.denied_syscalls_blocked,
        a.sealed_write_denied
    );
    bool live_triple_jail_admit = os_triple_jail_admit(
        a.got_seals,
        0x0FU,
        0x07U,
        0x05U,
        a.child.no_new_privs_ok,
        a.child.seccomp_installed,
        a.child.denied_syscalls_blocked,
        a.sealed_write_denied && a.sealed_ftruncate_denied && a.sealed_add_seals_denied,
        a.child.landlock_restricted && a.child.landlock_hostname_denied,
        a.sealed_mmap_ro_ok
    );

    bool vm_prog1_ok = (a.child.prog1.status == PCEK_VM_OK) &&
                       (a.child.prog1.val == 42ULL) &&
                       (a.child.prog1.steps == 10U);
    bool vm_prog2_ok = (a.child.prog2.status == PCEK_VM_OK) &&
                       (a.child.prog2.val == 184ULL) &&
                       (a.child.prog2.steps == 8U);
    bool vm_zero_fuel_ok = (a.child.zero_fuel.status == PCEK_VM_OUT_OF_FUEL);
    bool vm_low_fuel_ok = (a.child.low_fuel.status == PCEK_VM_OUT_OF_FUEL);

    ParityRow rows[PCEK_PARITY_ROW_COUNT];
    size_t matched = evaluate_parity_vectors(rows);
    bool parity_ok = (matched == PCEK_PARITY_ROW_COUNT);

    bool all_passed = sha_nist_ok &&
                      a.memfd_created &&
                      a.digest_verified &&
                      a.seals_0xf_ok &&
                      a.sealed_write_denied &&
                      a.sealed_ftruncate_denied &&
                      a.sealed_add_seals_denied &&
                      a.sealed_mmap_ro_ok &&
                      a.child.no_new_privs_ok &&
                      a.child.landlock_restricted &&
                      a.child.landlock_hostname_denied &&
                      a.child.seccomp_installed &&
                      a.child.socket_denied_eperm &&
                      a.child.execve_denied_eperm &&
                      a.child.ptrace_denied_eperm &&
                      a.child.denied_syscalls_blocked &&
                      live_gate_admit &&
                      live_triple_jail_admit &&
                      vm_prog1_ok &&
                      vm_prog2_ok &&
                      vm_zero_fuel_ok &&
                      vm_low_fuel_ok &&
                      parity_ok;

    if (!a.seals_0xf_ok || !a.sealed_write_denied || !a.sealed_ftruncate_denied ||
        !a.sealed_add_seals_denied) {
        fprintf(stderr, "WITNESS_M13_C11_SKIP_MEMFD_SEALS: memfd 0xF sealing check failed\n");
    }
    if (!a.child.seccomp_installed || !a.child.socket_denied_eperm ||
        !a.child.execve_denied_eperm || !a.child.ptrace_denied_eperm) {
        fprintf(stderr, "WITNESS_M14_C11_BYPASS_SECCOMP: seccomp-BPF syscall denial failed\n");
    }

    printf(
        "{\"tool\":\"pcek_sandbox\",\"mode\":\"self-test\","
        "\"sha256_nist_fips180_4\":%s,"
        "\"landlock_abi_version\":%d,"
        "\"memfd_created\":%s,"
        "\"memfd_digest_verified\":%s,"
        "\"memfd_seals_hex\":\"0x%x\","
        "\"memfd_seals_0xf_ok\":%s,"
        "\"sealed_write_denied\":%s,"
        "\"sealed_ftruncate_denied\":%s,"
        "\"sealed_add_seals_denied\":%s,"
        "\"sealed_mmap_ro_ok\":%s,"
        "\"no_new_privs\":%s,"
        "\"landlock_restricted\":%s,"
        "\"landlock_hostname_denied\":%s,"
        "\"seccomp_enabled\":%s,"
        "\"socket_denied_eperm\":%s,"
        "\"execve_denied_eperm\":%s,"
        "\"ptrace_denied_eperm\":%s,"
        "\"denied_syscalls_blocked\":%s,"
        "\"os_sandbox_admit_live\":%s,"
        "\"os_triple_jail_admit_live\":%s,"
        "\"vm_prog1_val\":%llu,"
        "\"vm_prog1_steps\":%u,"
        "\"vm_prog1_ok\":%s,"
        "\"vm_prog2_val\":%llu,"
        "\"vm_prog2_steps\":%u,"
        "\"vm_prog2_ok\":%s,"
        "\"vm_zero_fuel_out_of_fuel\":%s,"
        "\"vm_low_fuel_out_of_fuel\":%s,"
        "\"payload_sha256\":\"%s\","
        "\"payload_domain_sha256\":\"%s\","
        "\"parity_vectors_matched\":%zu,"
        "\"parity_vectors_total\":%u,"
        "\"passed\":%s}\n",
        sha_nist_ok ? "true" : "false",
        a.landlock_abi_version,
        a.memfd_created ? "true" : "false",
        a.digest_verified ? "true" : "false",
        a.got_seals,
        a.seals_0xf_ok ? "true" : "false",
        a.sealed_write_denied ? "true" : "false",
        a.sealed_ftruncate_denied ? "true" : "false",
        a.sealed_add_seals_denied ? "true" : "false",
        a.sealed_mmap_ro_ok ? "true" : "false",
        a.child.no_new_privs_ok ? "true" : "false",
        a.child.landlock_restricted ? "true" : "false",
        a.child.landlock_hostname_denied ? "true" : "false",
        a.child.seccomp_installed ? "true" : "false",
        a.child.socket_denied_eperm ? "true" : "false",
        a.child.execve_denied_eperm ? "true" : "false",
        a.child.ptrace_denied_eperm ? "true" : "false",
        a.child.denied_syscalls_blocked ? "true" : "false",
        live_gate_admit ? "true" : "false",
        live_triple_jail_admit ? "true" : "false",
        (unsigned long long)a.child.prog1.val,
        a.child.prog1.steps,
        vm_prog1_ok ? "true" : "false",
        (unsigned long long)a.child.prog2.val,
        a.child.prog2.steps,
        vm_prog2_ok ? "true" : "false",
        vm_zero_fuel_ok ? "true" : "false",
        vm_low_fuel_ok ? "true" : "false",
        a.payload_sha256_hex,
        a.payload_domain_hex,
        matched,
        PCEK_PARITY_ROW_COUNT,
        all_passed ? "true" : "false"
    );

    return all_passed ? 0 : 1;
}

static int run_eval_vectors(void) {
    ParityRow rows[PCEK_PARITY_ROW_COUNT];
    size_t matched = evaluate_parity_vectors(rows);
    bool passed = (matched == PCEK_PARITY_ROW_COUNT);

    printf("{\"tool\":\"pcek_sandbox\",\"mode\":\"eval-vectors\",\"checked\":%u,\"matched\":%zu,\"passed\":%s,\"vectors\":[",
           PCEK_PARITY_ROW_COUNT, matched, passed ? "true" : "false");
    for (size_t i = 0; i < PCEK_PARITY_ROW_COUNT; i++) {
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
