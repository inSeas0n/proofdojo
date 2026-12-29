//! Deterministic 8-opcode fuel-bounded stack VM bit-exact with Lean Pillar 53
//! (`ConstellationCore.ProofCarryingExecKernel.pcekVmExec`).
//!
//! Wire encoding (cross-language Lean <-> Rust <-> .wasm <-> WSL2 C11):
//! - `0x01` + 8-byte little-endian `u64` -> `Push(imm)`
//! - `0x02` -> `Add`  (pops `b`, then `a`; pushes `a.wrapping_add(b)`)
//! - `0x03` -> `Sub`  (pops `b`, then `a`; pushes `a.wrapping_sub(b)`)
//! - `0x04` -> `Mul`  (pops `b`, then `a`; pushes `a.wrapping_mul(b)`)
//! - `0x05` -> `Xor`  (pops `b`, then `a`; pushes `a ^ b`)
//! - `0x06` -> `Dup`  (duplicates top of stack)
//! - `0x07` -> `Swap` (swaps top two stack entries)
//! - `0x08` -> `Halt` (stops and returns top of stack)
//!
//! Max stack depth: `VM_MAX_STACK = 64`. Zero external crates, `#![forbid(unsafe_code)]`.

/// Maximum operand stack depth matching Lean `PCEK_VM_MAX_STACK`.
pub const VM_MAX_STACK: usize = 64;

pub const OP_PUSH: u8 = 0x01;
pub const OP_ADD: u8 = 0x02;
pub const OP_SUB: u8 = 0x03;
pub const OP_MUL: u8 = 0x04;
pub const OP_XOR: u8 = 0x05;
pub const OP_DUP: u8 = 0x06;
pub const OP_SWAP: u8 = 0x07;
pub const OP_HALT: u8 = 0x08;

/// Decoded 8-opcode VM instruction matching Lean `PcekOp`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VmOp {
    Push(u64),
    Add,
    Sub,
    Mul,
    Xor,
    Dup,
    Swap,
    Halt,
}

/// Successful halt output of `exec_ops` / `exec_bytecode`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VmOk {
    pub val: u64,
    pub steps: u32,
}

/// Deterministic failure statuses matching Lean `PcekVmResult` + wire decode error.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VmError {
    OutOfFuel = 1,
    StackUnderflow = 2,
    StackOverflow = 3,
    InvalidPc = 4,
    InvalidOpcode = 5,
}

impl VmError {
    pub const fn code(self) -> u32 {
        self as u32
    }

    pub const fn name(self) -> &'static str {
        match self {
            VmError::OutOfFuel => "OutOfFuel",
            VmError::StackUnderflow => "StackUnderflow",
            VmError::StackOverflow => "StackOverflow",
            VmError::InvalidPc => "InvalidPc",
            VmError::InvalidOpcode => "InvalidOpcode",
        }
    }
}

/// Encode a sequence of `VmOp` instructions into canonical wire bytecode.
pub fn encode_ops(ops: &[VmOp]) -> Vec<u8> {
    let mut out = Vec::with_capacity(ops.len() * 2);
    for &op in ops {
        match op {
            VmOp::Push(imm) => {
                out.push(OP_PUSH);
                out.extend_from_slice(&imm.to_le_bytes());
            }
            VmOp::Add => out.push(OP_ADD),
            VmOp::Sub => out.push(OP_SUB),
            VmOp::Mul => out.push(OP_MUL),
            VmOp::Xor => out.push(OP_XOR),
            VmOp::Dup => out.push(OP_DUP),
            VmOp::Swap => out.push(OP_SWAP),
            VmOp::Halt => out.push(OP_HALT),
        }
    }
    out
}

/// Decode canonical wire bytecode into `VmOp` instructions.
pub fn decode_bytecode(code: &[u8]) -> Result<Vec<VmOp>, VmError> {
    let mut ops = Vec::new();
    let mut i = 0usize;
    while i < code.len() {
        match code[i] {
            OP_PUSH => {
                if i + 9 > code.len() {
                    return Err(VmError::InvalidOpcode);
                }
                let mut imm_bytes = [0u8; 8];
                imm_bytes.copy_from_slice(&code[i + 1..i + 9]);
                ops.push(VmOp::Push(u64::from_le_bytes(imm_bytes)));
                i += 9;
            }
            OP_ADD => {
                ops.push(VmOp::Add);
                i += 1;
            }
            OP_SUB => {
                ops.push(VmOp::Sub);
                i += 1;
            }
            OP_MUL => {
                ops.push(VmOp::Mul);
                i += 1;
            }
            OP_XOR => {
                ops.push(VmOp::Xor);
                i += 1;
            }
            OP_DUP => {
                ops.push(VmOp::Dup);
                i += 1;
            }
            OP_SWAP => {
                ops.push(VmOp::Swap);
                i += 1;
            }
            OP_HALT => {
                ops.push(VmOp::Halt);
                i += 1;
            }
            _ => return Err(VmError::InvalidOpcode),
        }
    }
    Ok(ops)
}

/// Execute decoded `VmOp` instructions with an explicit fuel bound (`0` => `OutOfFuel`).
pub fn exec_ops(ops: &[VmOp], fuel: u32) -> Result<VmOk, VmError> {
    let mut stack: [u64; VM_MAX_STACK] = [0u64; VM_MAX_STACK];
    let mut sp: usize = 0;
    let mut pc: usize = 0;
    let mut rem: u32 = fuel;
    let mut steps: u32 = 0;

    loop {
        if rem == 0 {
            return Err(VmError::OutOfFuel);
        }
        rem -= 1;
        let Some(&op) = ops.get(pc) else {
            return Err(VmError::InvalidPc);
        };
        match op {
            VmOp::Push(imm) => {
                if sp >= VM_MAX_STACK {
                    return Err(VmError::StackOverflow);
                }
                stack[sp] = imm;
                sp += 1;
                pc += 1;
                steps += 1;
            }
            VmOp::Add => {
                if sp < 2 {
                    return Err(VmError::StackUnderflow);
                }
                let b = stack[sp - 1];
                let a = stack[sp - 2];
                stack[sp - 2] = a.wrapping_add(b);
                sp -= 1;
                pc += 1;
                steps += 1;
            }
            VmOp::Sub => {
                if sp < 2 {
                    return Err(VmError::StackUnderflow);
                }
                let b = stack[sp - 1];
                let a = stack[sp - 2];
                stack[sp - 2] = a.wrapping_sub(b);
                sp -= 1;
                pc += 1;
                steps += 1;
            }
            VmOp::Mul => {
                if sp < 2 {
                    return Err(VmError::StackUnderflow);
                }
                let b = stack[sp - 1];
                let a = stack[sp - 2];
                stack[sp - 2] = a.wrapping_mul(b);
                sp -= 1;
                pc += 1;
                steps += 1;
            }
            VmOp::Xor => {
                if sp < 2 {
                    return Err(VmError::StackUnderflow);
                }
                let b = stack[sp - 1];
                let a = stack[sp - 2];
                stack[sp - 2] = a ^ b;
                sp -= 1;
                pc += 1;
                steps += 1;
            }
            VmOp::Dup => {
                if sp < 1 {
                    return Err(VmError::StackUnderflow);
                }
                if sp >= VM_MAX_STACK {
                    return Err(VmError::StackOverflow);
                }
                stack[sp] = stack[sp - 1];
                sp += 1;
                pc += 1;
                steps += 1;
            }
            VmOp::Swap => {
                if sp < 2 {
                    return Err(VmError::StackUnderflow);
                }
                stack.swap(sp - 1, sp - 2);
                pc += 1;
                steps += 1;
            }
            VmOp::Halt => {
                if sp < 1 {
                    return Err(VmError::StackUnderflow);
                }
                return Ok(VmOk {
                    val: stack[sp - 1],
                    steps: steps + 1,
                });
            }
        }
    }
}

/// Decode and execute canonical wire bytecode with an explicit fuel bound.
/// Note: `fuel == 0` checks fuel before decoding/fetching so zero-fuel unconditionally yields `OutOfFuel`
/// on valid programs (matching Lean `pcek_vm_zero_fuel_out_of_fuel`).
pub fn exec_bytecode(code: &[u8], fuel: u32) -> Result<VmOk, VmError> {
    let ops = decode_bytecode(code)?;
    exec_ops(&ops, fuel)
}

/// Canonical VM Program 1: `(7 * 6 + 11) ^ (7 * 6 + 11) + 42 = 42` in `10` steps.
pub fn canonical_prog1_ops() -> Vec<VmOp> {
    vec![
        VmOp::Push(7),
        VmOp::Push(6),
        VmOp::Mul,
        VmOp::Push(11),
        VmOp::Add,
        VmOp::Dup,
        VmOp::Xor,
        VmOp::Push(42),
        VmOp::Add,
        VmOp::Halt,
    ]
}

/// Canonical VM Program 2: `((100 - 37) * 3) ^ 5 = 189 ^ 5 = 184` in `8` steps.
pub fn canonical_prog2_ops() -> Vec<VmOp> {
    vec![
        VmOp::Push(100),
        VmOp::Push(37),
        VmOp::Sub,
        VmOp::Push(3),
        VmOp::Mul,
        VmOp::Push(5),
        VmOp::Xor,
        VmOp::Halt,
    ]
}

/// Canonical wire bytecode for Program 1.
pub fn canonical_prog1_bytes() -> Vec<u8> {
    encode_ops(&canonical_prog1_ops())
}

/// Canonical wire bytecode for Program 2.
pub fn canonical_prog2_bytes() -> Vec<u8> {
    encode_ops(&canonical_prog2_ops())
}

/// Execute canonical program `1` (`prog1`) or `2` (`prog2`) with given fuel.
pub fn exec_canonical(prog_id: u32, fuel: u32) -> Result<VmOk, VmError> {
    match prog_id {
        1 => exec_bytecode(&canonical_prog1_bytes(), fuel),
        2 => exec_bytecode(&canonical_prog2_bytes(), fuel),
        _ => Err(VmError::InvalidOpcode),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_programs_match_lean_pillar53() {
        assert_eq!(
            exec_bytecode(&canonical_prog1_bytes(), 32),
            Ok(VmOk { val: 42, steps: 10 })
        );
        assert_eq!(
            exec_bytecode(&canonical_prog2_bytes(), 32),
            Ok(VmOk { val: 184, steps: 8 })
        );
        assert_eq!(
            exec_bytecode(&canonical_prog1_bytes(), 0),
            Err(VmError::OutOfFuel)
        );
        assert_eq!(
            exec_bytecode(&canonical_prog2_bytes(), 3),
            Err(VmError::OutOfFuel)
        );
    }

    #[test]
    fn swap_wrapping_arith_and_error_guards() {
        // 10 - 3 with swap: push 3, push 10, swap -> top is 3, below is 10 -> 10 - 3 = 7
        let prog_swap = encode_ops(&[VmOp::Push(3), VmOp::Push(10), VmOp::Swap, VmOp::Sub, VmOp::Halt]);
        assert_eq!(exec_bytecode(&prog_swap, 16), Ok(VmOk { val: 7, steps: 5 }));

        // Wrapping 64-bit subtraction: 0 - 1 == u64::MAX
        let prog_wrap = encode_ops(&[VmOp::Push(0), VmOp::Push(1), VmOp::Sub, VmOp::Halt]);
        assert_eq!(
            exec_bytecode(&prog_wrap, 16),
            Ok(VmOk {
                val: u64::MAX,
                steps: 4
            })
        );

        // Stack underflow on Halt with empty stack
        assert_eq!(
            exec_bytecode(&encode_ops(&[VmOp::Halt]), 8),
            Err(VmError::StackUnderflow)
        );

        // Stack overflow pushing 65 items
        let mut overflow_ops = vec![VmOp::Push(1); VM_MAX_STACK + 1];
        overflow_ops.push(VmOp::Halt);
        assert_eq!(
            exec_bytecode(&encode_ops(&overflow_ops), 128),
            Err(VmError::StackOverflow)
        );

        // Invalid PC when program ends without Halt
        assert_eq!(
            exec_bytecode(&encode_ops(&[VmOp::Push(9)]), 8),
            Err(VmError::InvalidPc)
        );

        // Invalid opcode byte
        assert_eq!(exec_bytecode(&[0xFF], 8), Err(VmError::InvalidOpcode));
    }
}
