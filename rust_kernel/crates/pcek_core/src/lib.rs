#![forbid(unsafe_code)]

//! Pure-Rust, zero-dependency Proof-Carrying Execution Kernel (`pcek_core`).
//!
//! Modules:
//! - `sha256`: NIST FIPS 180-4 SHA-256, SHA-512, and `PCEK_V1\0` domain-separated hashing.
//! - `ed25519`: RFC 8032 Ed25519 strict pure-Rust verification over GF(2^255 - 19).
//! - `tlog`: RFC 6962 / C2SP Merkle inclusion, consistency, checkpoint parsing, and 3f+1 witness quorum.
//! - `pcek`: Bit-exact Pillar 53 6-pillar admission state machine and lock-free atomic WASM I/O buffers.

pub mod ed25519;
pub mod pcek;
pub mod sha256;
pub mod tlog;
