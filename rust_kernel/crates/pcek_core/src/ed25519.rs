//! Pure-Rust RFC 8032 Ed25519 strict verification (plus deterministic test signing).
//! Zero external crates, `#![forbid(unsafe_code)]` enforced at crate root.
//!
//! Enforces strict non-malleability (`S < L`), strict canonical point encoding (`y < p` and
//! rejecting negative zero `x = 0, sign = 1`), on-curve validation, and small-order / torsion
//! rejection (`8*A != O` and `8*R != O`) with exact subgroup verification `[S]B == R + [k]A`.

use crate::sha256::{sha512, Sha512};

const MASK51_64: u64 = (1u64 << 51) - 1;
const MASK51_128: u128 = (1u128 << 51) - 1;

/// Group order L = 2^252 + 27742317777372353535851937790883648493 in little-endian bytes.
pub const ED25519_ORDER_L: [u8; 32] = [
    0xed, 0xd3, 0xf5, 0x5c, 0x1a, 0x63, 0x12, 0x58,
    0xd6, 0x9c, 0xf7, 0xa2, 0xde, 0xf9, 0xde, 0x14,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x10,
];

const L_U64: [u64; 4] = [
    0x5812_631a_5cf5_d3ed,
    0x14de_f9de_a2f7_9cd6,
    0x0000_0000_0000_0000,
    0x1000_0000_0000_0000,
];

/// Detailed cryptographic verification verdict aligned with Pillar 53 `crypto_receipt_admit`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Ed25519Verdict {
    pub sig_len_ok: bool,
    pub pubkey_len_ok: bool,
    pub s_canonical: bool,
    pub point_on_curve: bool,
    pub cofactor_clear: bool,
    pub verified: bool,
}

impl Ed25519Verdict {
    /// Compact bitmask for WASM / C ABI consumers:
    /// bit 0 = verified, bit 1 = s_canonical, bit 2 = point_on_curve,
    /// bit 3 = cofactor_clear, bit 4 = sig_len_ok, bit 5 = pubkey_len_ok.
    pub fn to_bitmask(self) -> u32 {
        (self.verified as u32)
            | ((self.s_canonical as u32) << 1)
            | ((self.point_on_curve as u32) << 2)
            | ((self.cofactor_clear as u32) << 3)
            | ((self.sig_len_ok as u32) << 4)
            | ((self.pubkey_len_ok as u32) << 5)
    }
}

/* ==================== Field Arithmetic GF(2^255 - 19) ==================== */

/// Element of GF(2^255 - 19) in radix-2^51 representation; each limb kept < 2^51.
#[derive(Debug, Clone, Copy)]
struct Fe([u64; 5]);

impl Fe {
    const fn zero() -> Self {
        Self([0, 0, 0, 0, 0])
    }

    const fn one() -> Self {
        Self([1, 0, 0, 0, 0])
    }

    const fn from_u64(v: u64) -> Self {
        Self([v & MASK51_64, v >> 51, 0, 0, 0])
    }

    fn reduce_u128(mut c: [u128; 5]) -> Self {
        for _ in 0..2 {
            c[1] += c[0] >> 51;
            c[0] &= MASK51_128;
            c[2] += c[1] >> 51;
            c[1] &= MASK51_128;
            c[3] += c[2] >> 51;
            c[2] &= MASK51_128;
            c[4] += c[3] >> 51;
            c[3] &= MASK51_128;
            c[0] += (c[4] >> 51) * 19;
            c[4] &= MASK51_128;
        }
        Self([
            c[0] as u64,
            c[1] as u64,
            c[2] as u64,
            c[3] as u64,
            c[4] as u64,
        ])
    }

    fn add(&self, rhs: &Self) -> Self {
        Self::reduce_u128([
            self.0[0] as u128 + rhs.0[0] as u128,
            self.0[1] as u128 + rhs.0[1] as u128,
            self.0[2] as u128 + rhs.0[2] as u128,
            self.0[3] as u128 + rhs.0[3] as u128,
            self.0[4] as u128 + rhs.0[4] as u128,
        ])
    }

    fn sub(&self, rhs: &Self) -> Self {
        // Add 2*p before subtracting so every limb stays strictly non-negative.
        const P2_0: u128 = 2 * ((1u128 << 51) - 19);
        const P2_N: u128 = 2 * ((1u128 << 51) - 1);
        Self::reduce_u128([
            (self.0[0] as u128 + P2_0) - rhs.0[0] as u128,
            (self.0[1] as u128 + P2_N) - rhs.0[1] as u128,
            (self.0[2] as u128 + P2_N) - rhs.0[2] as u128,
            (self.0[3] as u128 + P2_N) - rhs.0[3] as u128,
            (self.0[4] as u128 + P2_N) - rhs.0[4] as u128,
        ])
    }

    fn neg(&self) -> Self {
        Self::zero().sub(self)
    }

    fn mul(&self, rhs: &Self) -> Self {
        let a0 = self.0[0] as u128;
        let a1 = self.0[1] as u128;
        let a2 = self.0[2] as u128;
        let a3 = self.0[3] as u128;
        let a4 = self.0[4] as u128;

        let b0 = rhs.0[0] as u128;
        let b1 = rhs.0[1] as u128;
        let b2 = rhs.0[2] as u128;
        let b3 = rhs.0[3] as u128;
        let b4 = rhs.0[4] as u128;

        let b1_19 = b1 * 19;
        let b2_19 = b2 * 19;
        let b3_19 = b3 * 19;
        let b4_19 = b4 * 19;

        let c0 = a0 * b0 + a1 * b4_19 + a2 * b3_19 + a3 * b2_19 + a4 * b1_19;
        let c1 = a0 * b1 + a1 * b0 + a2 * b4_19 + a3 * b3_19 + a4 * b2_19;
        let c2 = a0 * b2 + a1 * b1 + a2 * b0 + a3 * b4_19 + a4 * b3_19;
        let c3 = a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a4 * b4_19;
        let c4 = a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0;

        Self::reduce_u128([c0, c1, c2, c3, c4])
    }

    fn square(&self) -> Self {
        self.mul(self)
    }

    /// Canonical 32-byte little-endian encoding in `[0, p - 1]`.
    fn to_bytes(self) -> [u8; 32] {
        let mut h = self.0;
        let mut q = (h[0] + 19) >> 51;
        q = (h[1] + q) >> 51;
        q = (h[2] + q) >> 51;
        q = (h[3] + q) >> 51;
        q = (h[4] + q) >> 51;

        h[0] += 19 * q;
        let mut c = h[0] >> 51;
        h[0] &= MASK51_64;
        h[1] += c;
        c = h[1] >> 51;
        h[1] &= MASK51_64;
        h[2] += c;
        c = h[2] >> 51;
        h[2] &= MASK51_64;
        h[3] += c;
        c = h[3] >> 51;
        h[3] &= MASK51_64;
        h[4] += c;
        h[4] &= MASK51_64;

        let w0 = h[0] | (h[1] << 51);
        let w1 = (h[1] >> 13) | (h[2] << 38);
        let w2 = (h[2] >> 26) | (h[3] << 25);
        let w3 = (h[3] >> 39) | (h[4] << 12);

        let mut out = [0u8; 32];
        out[0..8].copy_from_slice(&w0.to_le_bytes());
        out[8..16].copy_from_slice(&w1.to_le_bytes());
        out[16..24].copy_from_slice(&w2.to_le_bytes());
        out[24..32].copy_from_slice(&w3.to_le_bytes());
        out
    }

    /// Decode the low 255 bits of a 32-byte little-endian buffer, strictly rejecting `y >= p`.
    fn from_bytes_canonical_255(bytes: &[u8; 32]) -> Option<Self> {
        let load64 = |off: usize| -> u64 {
            u64::from_le_bytes([
                bytes[off],
                bytes[off + 1],
                bytes[off + 2],
                bytes[off + 3],
                bytes[off + 4],
                bytes[off + 5],
                bytes[off + 6],
                bytes[off + 7],
            ])
        };

        let l0 = load64(0) & MASK51_64;
        let l1 = (load64(6) >> 3) & MASK51_64;
        let l2 = (load64(12) >> 6) & MASK51_64;
        let l3 = (load64(19) >> 1) & MASK51_64;
        let l4 = (load64(24) >> 12) & MASK51_64;

        // Strictly reject non-canonical y >= 2^255 - 19.
        let mut q = (l0 + 19) >> 51;
        q = (l1 + q) >> 51;
        q = (l2 + q) >> 51;
        q = (l3 + q) >> 51;
        q = (l4 + q) >> 51;
        if q != 0 {
            return None;
        }
        Some(Self([l0, l1, l2, l3, l4]))
    }

    fn eq_ct(&self, other: &Self) -> bool {
        let a = self.to_bytes();
        let b = other.to_bytes();
        let mut diff = 0u8;
        for i in 0..32 {
            diff |= a[i] ^ b[i];
        }
        diff == 0
    }

    fn is_zero(&self) -> bool {
        self.eq_ct(&Self::zero())
    }

    fn is_negative(&self) -> bool {
        (self.to_bytes()[0] & 1) == 1
    }

    /// Compute `self^(2^255 - 21) = self^(p - 2)` (multiplicative inverse for non-zero elements).
    fn invert(&self) -> Self {
        let mut res = Self::one();
        // Bits 254 down to 0 of (2^255 - 21): all 1 except bits 2 and 4.
        for bit in (0..255).rev() {
            res = res.square();
            if bit != 2 && bit != 4 {
                res = res.mul(self);
            }
        }
        res
    }

    /// Compute `self^((p - 5) / 8) = self^(2^252 - 3)`.
    fn pow_p_minus_5_div_8(&self) -> Self {
        let mut res = Self::one();
        // Bits 251 down to 0 of (2^252 - 3): all 1 except bit 1.
        for bit in (0..252).rev() {
            res = res.square();
            if bit != 1 {
                res = res.mul(self);
            }
        }
        res
    }

    /// Compute `2^((p - 1) / 4) = sqrt(-1) mod p`.
    fn sqrt_m1() -> Self {
        let base = Self::from_u64(2);
        let mut res = Self::one();
        // Bits 252 down to 0 of (2^253 - 5): all 1 except bit 2.
        for bit in (0..253).rev() {
            res = res.square();
            if bit != 2 {
                res = res.mul(&base);
            }
        }
        res
    }

    /// Curve constant `d = -121665 / 121666 mod p`.
    fn curve_d() -> Self {
        Self::zero()
            .sub(&Self::from_u64(121_665))
            .mul(&Self::from_u64(121_666).invert())
    }
}

/* ==================== Extended Twisted Edwards Curve Points ==================== */

/// Extended homogeneous coordinates `(X : Y : Z : T)` on `-x^2 + y^2 = 1 + d*x^2*y^2`,
/// where `x = X/Z`, `y = Y/Z`, `x*y = T/Z`.
#[derive(Debug, Clone, Copy)]
struct Point {
    x: Fe,
    y: Fe,
    z: Fe,
    t: Fe,
}

impl Point {
    fn identity() -> Self {
        Self {
            x: Fe::zero(),
            y: Fe::one(),
            z: Fe::one(),
            t: Fe::zero(),
        }
    }

    /// RFC 8032 §5.1 base point `B` with `y = 4/5 mod p` and even `x`.
    fn basepoint() -> Self {
        let by = Fe::from_u64(4).mul(&Fe::from_u64(5).invert());
        Self::from_y_and_sign(by, false).expect("RFC 8032 basepoint is valid")
    }

    /// Complete unified twisted Edwards addition (`a = -1`, RFC 8032 §5.1.4).
    fn add(&self, other: &Self, two_d: &Fe) -> Self {
        let a = self.y.sub(&self.x).mul(&other.y.sub(&other.x));
        let b = self.y.add(&self.x).mul(&other.y.add(&other.x));
        let c = self.t.mul(two_d).mul(&other.t);
        let d = self.z.add(&self.z).mul(&other.z);
        let e = b.sub(&a);
        let f = d.sub(&c);
        let g = d.add(&c);
        let h = b.add(&a);
        Self {
            x: e.mul(&f),
            y: g.mul(&h),
            z: f.mul(&g),
            t: e.mul(&h),
        }
    }

    fn double(&self, two_d: &Fe) -> Self {
        self.add(self, two_d)
    }

    fn eq_proj(&self, other: &Self) -> bool {
        self.x.mul(&other.z).eq_ct(&other.x.mul(&self.z))
            && self.y.mul(&other.z).eq_ct(&other.y.mul(&self.z))
    }

    fn is_identity(&self) -> bool {
        self.eq_proj(&Self::identity())
    }

    /// True iff `8 * P == Identity` (order divides cofactor 8: order 1, 2, 4, or 8).
    fn is_small_order(&self, two_d: &Fe) -> bool {
        let p2 = self.double(two_d);
        let p4 = p2.double(two_d);
        let p8 = p4.double(two_d);
        p8.is_identity()
    }

    /// Scalar multiplication `[s] * self` for a 256-bit little-endian scalar `s`.
    fn scalar_mul(&self, scalar: &[u8; 32], two_d: &Fe) -> Self {
        let mut acc = Self::identity();
        let mut base = *self;
        for &byte in scalar {
            for bit in 0..8 {
                if ((byte >> bit) & 1) == 1 {
                    acc = acc.add(&base, two_d);
                }
                base = base.double(two_d);
            }
        }
        acc
    }

    /// Compress to canonical 32-byte RFC 8032 encoding.
    fn compress(&self) -> [u8; 32] {
        let z_inv = self.z.invert();
        let x = self.x.mul(&z_inv);
        let y = self.y.mul(&z_inv);
        let mut out = y.to_bytes();
        if x.is_negative() {
            out[31] |= 0x80;
        }
        out
    }

    fn from_y_and_sign(y: Fe, sign: bool) -> Option<Self> {
        let d = Fe::curve_d();
        let y2 = y.square();
        let u = y2.sub(&Fe::one());
        let v = d.mul(&y2).add(&Fe::one());

        // Candidate x = u * v^3 * (u * v^7)^((p - 5) / 8)
        let v2 = v.square();
        let v3 = v2.mul(&v);
        let v6 = v3.square();
        let uv7 = u.mul(&v6).mul(&v);
        let mut x = u.mul(&v3).mul(&uv7.pow_p_minus_5_div_8());

        let vx2 = v.mul(&x.square());
        if !vx2.eq_ct(&u) {
            if vx2.eq_ct(&u.neg()) {
                x = x.mul(&Fe::sqrt_m1());
            } else {
                return None;
            }
        }

        // RFC 8032 §5.1.3: strictly reject x = 0 with sign bit set.
        if x.is_zero() && sign {
            return None;
        }
        if x.is_negative() != sign {
            x = x.neg();
        }

        // Explicit curve equation check: -x^2 + y^2 == 1 + d*x^2*y^2.
        let x2 = x.square();
        let lhs = y2.sub(&x2);
        let rhs = Fe::one().add(&d.mul(&x2).mul(&y2));
        if !lhs.eq_ct(&rhs) {
            return None;
        }

        Some(Self {
            x,
            y,
            z: Fe::one(),
            t: x.mul(&y),
        })
    }

    /// Strict RFC 8032 §5.1.3 point decompression rejecting non-canonical `y >= p` and non-curve encodings.
    fn decompress_strict(bytes: &[u8; 32]) -> Option<Self> {
        let sign = (bytes[31] >> 7) == 1;
        let y = Fe::from_bytes_canonical_255(bytes)?;
        Self::from_y_and_sign(y, sign)
    }
}

/* ==================== Scalar Arithmetic Modulo L ==================== */

/// True iff the 32-byte little-endian unsigned integer `s` satisfies `s < L`.
pub fn is_canonical_scalar(s: &[u8; 32]) -> bool {
    for i in (0..32).rev() {
        if s[i] < ED25519_ORDER_L[i] {
            return true;
        }
        if s[i] > ED25519_ORDER_L[i] {
            return false;
        }
    }
    false
}

fn ge_u256(a: &[u64; 4], b: &[u64; 4]) -> bool {
    for i in (0..4).rev() {
        if a[i] > b[i] {
            return true;
        }
        if a[i] < b[i] {
            return false;
        }
    }
    true
}

fn sub_u256(a: &[u64; 4], b: &[u64; 4]) -> [u64; 4] {
    let mut out = [0u64; 4];
    let mut borrow = 0u128;
    for i in 0..4 {
        let ai = a[i] as u128;
        let bi = b[i] as u128 + borrow;
        if ai >= bi {
            out[i] = (ai - bi) as u64;
            borrow = 0;
        } else {
            out[i] = ((1u128 << 64) + ai - bi) as u64;
            borrow = 1;
        }
    }
    out
}

fn shl1_or_bit(a: &[u64; 4], bit: u64) -> [u64; 4] {
    [
        (a[0] << 1) | bit,
        (a[1] << 1) | (a[0] >> 63),
        (a[2] << 1) | (a[1] >> 63),
        (a[3] << 1) | (a[2] >> 63),
    ]
}

fn u256_to_le_bytes(a: &[u64; 4]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for i in 0..4 {
        out[8 * i..8 * i + 8].copy_from_slice(&a[i].to_le_bytes());
    }
    out
}

/// Exact reduction of a 512-bit little-endian integer modulo group order `L`.
/// Since `L < 2^253`, `2 * rem + bit < 2^254 < 2^256`, so `[u64; 4]` never overflows.
fn scalar_reduce_512(wide: &[u8; 64]) -> [u8; 32] {
    let mut rem = [0u64; 4];
    for byte_idx in (0..64).rev() {
        let b = wide[byte_idx];
        for bit_idx in (0..8).rev() {
            let bit = ((b >> bit_idx) & 1) as u64;
            rem = shl1_or_bit(&rem, bit);
            if ge_u256(&rem, &L_U64) {
                rem = sub_u256(&rem, &L_U64);
            }
        }
    }
    u256_to_le_bytes(&rem)
}

/// Compute `(r + k * s) mod L` using exact 512-bit schoolbook product + `scalar_reduce_512`.
fn scalar_mul_add_mod_l(k: &[u8; 32], s: &[u8; 32], r: &[u8; 32]) -> [u8; 32] {
    let load = |arr: &[u8; 32]| -> [u64; 4] {
        [
            u64::from_le_bytes(arr[0..8].try_into().unwrap()),
            u64::from_le_bytes(arr[8..16].try_into().unwrap()),
            u64::from_le_bytes(arr[16..24].try_into().unwrap()),
            u64::from_le_bytes(arr[24..32].try_into().unwrap()),
        ]
    };
    let ka = load(k);
    let sa = load(s);
    let ra = load(r);

    let mut acc = [0u128; 8];
    for i in 0..4 {
        acc[i] = ra[i] as u128;
    }
    for i in 0..4 {
        for j in 0..4 {
            let prod = (ka[i] as u128) * (sa[j] as u128);
            let lo = prod & 0xffff_ffff_ffff_ffff;
            let hi = prod >> 64;
            acc[i + j] += lo;
            if i + j + 1 < 8 {
                acc[i + j + 1] += hi;
            }
        }
    }

    let mut wide = [0u8; 64];
    let mut carry = 0u128;
    for i in 0..8 {
        let sum = acc[i] + carry;
        let limb = (sum & 0xffff_ffff_ffff_ffff) as u64;
        carry = sum >> 64;
        wide[8 * i..8 * i + 8].copy_from_slice(&limb.to_le_bytes());
    }
    scalar_reduce_512(&wide)
}

/* ==================== Public RFC 8032 API ==================== */

/// Strict pure-Rust RFC 8032 Ed25519 signature verification.
pub fn ed25519_verify(pubkey: &[u8], msg: &[u8], sig: &[u8]) -> Ed25519Verdict {
    let pubkey_len_ok = pubkey.len() == 32;
    let sig_len_ok = sig.len() == 64;
    if !pubkey_len_ok || !sig_len_ok {
        return Ed25519Verdict {
            sig_len_ok,
            pubkey_len_ok,
            s_canonical: false,
            point_on_curve: false,
            cofactor_clear: false,
            verified: false,
        };
    }

    let mut pk_bytes = [0u8; 32];
    pk_bytes.copy_from_slice(pubkey);
    let mut r_bytes = [0u8; 32];
    r_bytes.copy_from_slice(&sig[0..32]);
    let mut s_bytes = [0u8; 32];
    s_bytes.copy_from_slice(&sig[32..64]);

    let s_canonical = is_canonical_scalar(&s_bytes);

    let d = Fe::curve_d();
    let two_d = d.add(&d);

    let pk_point = Point::decompress_strict(&pk_bytes);
    let r_point = Point::decompress_strict(&r_bytes);

    let (Some(a_pt), Some(r_pt)) = (pk_point, r_point) else {
        return Ed25519Verdict {
            sig_len_ok: true,
            pubkey_len_ok: true,
            s_canonical,
            point_on_curve: false,
            cofactor_clear: false,
            verified: false,
        };
    };

    let cofactor_clear = !a_pt.is_small_order(&two_d) && !r_pt.is_small_order(&two_d);
    if !s_canonical || !cofactor_clear {
        return Ed25519Verdict {
            sig_len_ok: true,
            pubkey_len_ok: true,
            s_canonical,
            point_on_curve: true,
            cofactor_clear,
            verified: false,
        };
    }

    // RFC 8032 §5.1.7: k = SHA-512(dom || R || A || M) mod L
    let mut hasher = Sha512::new();
    hasher.update(&r_bytes);
    hasher.update(&pk_bytes);
    hasher.update(msg);
    let h_digest = hasher.finalize();
    let k = scalar_reduce_512(&h_digest);

    // Strict prime-subgroup equation: [S]B == R + [k]A
    let base = Point::basepoint();
    let lhs = base.scalar_mul(&s_bytes, &two_d);
    let ka = a_pt.scalar_mul(&k, &two_d);
    let rhs = r_pt.add(&ka, &two_d);
    let verified = lhs.eq_proj(&rhs);

    Ed25519Verdict {
        sig_len_ok: true,
        pubkey_len_ok: true,
        s_canonical: true,
        point_on_curve: true,
        cofactor_clear: true,
        verified,
    }
}

/// Build canonical length-prefixed domain-separated signing payload:
/// `(domain_tag.len() as u32).to_le_bytes() || domain_tag || payload`.
pub fn domain_signing_bytes(domain_tag: &[u8], payload: &[u8]) -> Vec<u8> {
    let mut msg = Vec::with_capacity(4 + domain_tag.len() + payload.len());
    msg.extend_from_slice(&(domain_tag.len() as u32).to_le_bytes());
    msg.extend_from_slice(domain_tag);
    msg.extend_from_slice(payload);
    msg
}

/// Domain-separated RFC 8032 Ed25519 verification rejecting empty domain tags and tag mismatches.
pub fn ed25519_verify_domain(
    pubkey: &[u8],
    domain_tag: &[u8],
    payload: &[u8],
    sig: &[u8],
) -> Ed25519Verdict {
    if domain_tag.is_empty() {
        return Ed25519Verdict {
            sig_len_ok: sig.len() == 64,
            pubkey_len_ok: pubkey.len() == 32,
            s_canonical: false,
            point_on_curve: false,
            cofactor_clear: false,
            verified: false,
        };
    }
    let msg = domain_signing_bytes(domain_tag, payload);
    ed25519_verify(pubkey, &msg, sig)
}

/// Deterministic RFC 8032 §5.1.6 key derivation and signing from a 32-byte seed.
/// Returns `(public_key_32, signature_64)`.
pub fn ed25519_sign_from_seed(seed: &[u8; 32], msg: &[u8]) -> ([u8; 32], [u8; 64]) {
    let h = sha512(seed);
    let mut s = [0u8; 32];
    s.copy_from_slice(&h[0..32]);
    s[0] &= 248;
    s[31] &= 63;
    s[31] |= 64;
    let prefix = &h[32..64];

    let d = Fe::curve_d();
    let two_d = d.add(&d);
    let base = Point::basepoint();
    let a_bytes = base.scalar_mul(&s, &two_d).compress();

    let mut r_hasher = Sha512::new();
    r_hasher.update(prefix);
    r_hasher.update(msg);
    let r = scalar_reduce_512(&r_hasher.finalize());

    let r_bytes = base.scalar_mul(&r, &two_d).compress();

    let mut k_hasher = Sha512::new();
    k_hasher.update(&r_bytes);
    k_hasher.update(&a_bytes);
    k_hasher.update(msg);
    let k = scalar_reduce_512(&k_hasher.finalize());

    let s_sig = scalar_mul_add_mod_l(&k, &s, &r);
    let mut sig = [0u8; 64];
    sig[0..32].copy_from_slice(&r_bytes);
    sig[32..64].copy_from_slice(&s_sig);
    (a_bytes, sig)
}

/// Add scalar `L` to the `S` half of a signature (creating a malleable `S' = S + L` forgery test).
pub fn add_order_l_to_sig_s(sig: &[u8; 64]) -> [u8; 64] {
    let mut out = *sig;
    let mut carry = 0u16;
    for i in 0..32 {
        let sum = (out[32 + i] as u16) + (ED25519_ORDER_L[i] as u16) + carry;
        out[32 + i] = (sum & 0xff) as u8;
        carry = sum >> 8;
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sha256::hex_to_bytes;

    fn h(s: &str) -> Vec<u8> {
        hex_to_bytes(s).expect("valid test hex")
    }

    #[test]
    fn field_and_curve_algebraic_identities() {
        let sq = Fe::sqrt_m1();
        assert!(sq.square().eq_ct(&Fe::one().neg()));

        let d = Fe::curve_d();
        let prod = d.mul(&Fe::from_u64(121_666));
        assert!(prod.eq_ct(&Fe::from_u64(121_665).neg()));

        let two_d = d.add(&d);
        let b = Point::basepoint();
        let mut expected_b = [0x66u8; 32];
        expected_b[0] = 0x58;
        assert_eq!(b.compress(), expected_b);

        // [L]B == Identity
        assert!(b.scalar_mul(&ED25519_ORDER_L, &two_d).is_identity());
    }

    #[test]
    fn rfc8032_section_7_1_test_vectors_1_2_3_and_signing_parity() {
        let vectors = [
            (
                "TV1",
                "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60",
                "",
                "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a",
                "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b",
            ),
            (
                "TV2",
                "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb",
                "72",
                "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c",
                "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00",
            ),
            (
                "TV3",
                "c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7",
                "af82",
                "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025",
                "6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a",
            ),
        ];

        for (name, sk_hex, msg_hex, pk_hex, sig_hex) in vectors {
            let sk: [u8; 32] = h(sk_hex).try_into().unwrap();
            let msg = h(msg_hex);
            let pk = h(pk_hex);
            let sig = h(sig_hex);

            let (derived_pk, derived_sig) = ed25519_sign_from_seed(&sk, &msg);
            assert_eq!(derived_pk.as_slice(), pk.as_slice(), "{name} pubkey derivation mismatch");
            assert_eq!(derived_sig.as_slice(), sig.as_slice(), "{name} signature derivation mismatch");

            let verdict = ed25519_verify(&pk, &msg, &sig);
            assert!(verdict.verified, "{name} should verify");
            assert!(verdict.sig_len_ok && verdict.pubkey_len_ok);
            assert!(verdict.s_canonical && verdict.point_on_curve && verdict.cofactor_clear);
        }
    }

    #[test]
    fn rfc8032_negative_controls_all_rejected() {
        let pk = h("fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025");
        let msg = h("af82");
        let sig_vec = h("6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a");
        let sig_arr: [u8; 64] = sig_vec.clone().try_into().unwrap();

        // (a) Flipped bit in signature
        let mut flipped_sig = sig_vec.clone();
        flipped_sig[0] ^= 0x01;
        let v_sig = ed25519_verify(&pk, &msg, &flipped_sig);
        assert!(!v_sig.verified);

        // (b) Flipped bit in message
        let mut flipped_msg = msg.clone();
        flipped_msg[0] ^= 0x80;
        let v_msg = ed25519_verify(&pk, &flipped_msg, &sig_vec);
        assert!(!v_msg.verified);

        // (c) Malleable S' = S + L signature
        let malleable = add_order_l_to_sig_s(&sig_arr);
        let v_mal = ed25519_verify(&pk, &msg, &malleable);
        assert!(!v_mal.s_canonical);
        assert!(!v_mal.verified);

        // (d) Truncated 63-byte signature
        let v_trunc = ed25519_verify(&pk, &msg, &sig_vec[..63]);
        assert!(!v_trunc.sig_len_ok);
        assert!(!v_trunc.verified);

        // (e) Wrong domain tag
        let seed: [u8; 32] = h("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60")
            .try_into()
            .unwrap();
        let payload = b"proofdojo-receipt-payload";
        let dom_msg = domain_signing_bytes(b"PCEK_V1", payload);
        let (dom_pk, dom_sig) = ed25519_sign_from_seed(&seed, &dom_msg);
        assert!(ed25519_verify_domain(&dom_pk, b"PCEK_V1", payload, &dom_sig).verified);
        assert!(!ed25519_verify_domain(&dom_pk, b"PCEK_V2", payload, &dom_sig).verified);
        assert!(!ed25519_verify_domain(&dom_pk, b"", payload, &dom_sig).verified);

        // (f) Small-order torsion public keys (order 1 identity, order 2, order 4, order 8)
        let mut id_pk = [0u8; 32];
        id_pk[0] = 0x01; // y = 1, x = 0 (order 1)
        let mut ord2_pk = [0xffu8; 32];
        ord2_pk[0] = 0xec;
        ord2_pk[31] = 0x7f; // y = p - 1, x = 0 (order 2)
        let ord4_pk = [0u8; 32]; // y = 0, x = sqrt(-1) (order 4)
        let ord8_pk = h("c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac037a");

        for torsion_pk in [&id_pk[..], &ord2_pk[..], &ord4_pk[..], &ord8_pk[..]] {
            let v_tor = ed25519_verify(torsion_pk, &msg, &sig_vec);
            assert!(v_tor.point_on_curve, "torsion point should decode on curve");
            assert!(!v_tor.cofactor_clear, "torsion point must fail cofactor_clear");
            assert!(!v_tor.verified, "torsion pubkey must be rejected");
        }

        // (g) Non-canonical y >= p (y = 2^255 - 19 = p)
        let mut non_canon_pk = [0xffu8; 32];
        non_canon_pk[0] = 0xed;
        non_canon_pk[31] = 0x7f;
        let v_nc = ed25519_verify(&non_canon_pk, &msg, &sig_vec);
        assert!(!v_nc.point_on_curve);
        assert!(!v_nc.verified);
    }
}
