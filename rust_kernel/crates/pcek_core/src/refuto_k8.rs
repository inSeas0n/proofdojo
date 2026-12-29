//! Browser-executable Refuto Kernel `#8` vacuity-cheat trap evaluator matching
//! `arXiv:2612.29792` and `palomar-verify` Kernel `#8`:
//!
//! - `v01` (`IsSafePos x := x = x ∨ x < 0`, positive-only) -> `refuted_triv_true_pos`
//! - `v02` (`ValidInputNeg x := x < x`, negative-only antecedent) -> `refuted_triv_false_neg`
//! - `v03` (`GuardedSafe r n := match r with | 0 => True | _ + 1 => n < r`, retained `1 ≤ r`)
//!   -> `refuted_padoa_underconstrained`
//! - `clean` (`NonVacuousBound r n := n < r` with witness `(r=2, n=1)` and counterexample `(r=1, n=1)`)
//!   -> `PASS_REFUTO_CLEAN`
//!
//! Zero external crates, `#![forbid(unsafe_code)]`.

/// Refuto Kernel `#8` case identifier.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RefutoK8Case {
    V01TrivTruePos = 0,
    V02TrivFalseNeg = 1,
    V03PadoaUnderconstrained = 2,
    CleanNonVacuous = 3,
}

impl RefutoK8Case {
    pub const fn from_u32(v: u32) -> Option<Self> {
        match v {
            0 => Some(Self::V01TrivTruePos),
            1 => Some(Self::V02TrivFalseNeg),
            2 => Some(Self::V03PadoaUnderconstrained),
            3 => Some(Self::CleanNonVacuous),
            _ => None,
        }
    }

    pub const fn id_str(self) -> &'static str {
        match self {
            Self::V01TrivTruePos => "v01",
            Self::V02TrivFalseNeg => "v02",
            Self::V03PadoaUnderconstrained => "v03",
            Self::CleanNonVacuous => "clean",
        }
    }
}

/// Refuto Kernel `#8` verdict status code.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RefutoK8Verdict {
    PassRefutoClean = 0,
    RefutedTrivTruePos = 1,
    RefutedTrivFalseNeg = 2,
    RefutedPadoaUnderconstrained = 3,
}

impl RefutoK8Verdict {
    pub const fn code(self) -> u32 {
        self as u32
    }

    pub const fn token(self) -> &'static str {
        match self {
            Self::PassRefutoClean => "PASS_REFUTO_CLEAN",
            Self::RefutedTrivTruePos => "refuted_triv_true_pos",
            Self::RefutedTrivFalseNeg => "refuted_triv_false_neg",
            Self::RefutedPadoaUnderconstrained => "refuted_padoa_underconstrained",
        }
    }
}

/// Complete structured evaluation report for a Refuto Kernel `#8` case.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RefutoK8Report {
    pub case_id: &'static str,
    pub spec_name: &'static str,
    pub spec_expr: &'static str,
    pub polarity: &'static str,
    pub verdict: RefutoK8Verdict,
    pub refuted: bool,
    pub sat_count: u32,
    pub unsat_count: u32,
    pub padoa_divergences: u32,
    pub witness: &'static str,
}

impl RefutoK8Report {
    /// Deterministic compact JSON representation matching browser & CLI display.
    pub fn to_json(&self) -> String {
        format!(
            "{{\"case_id\":\"{}\",\"spec_name\":\"{}\",\"spec_expr\":\"{}\",\"polarity\":\"{}\",\"verdict\":\"{}\",\"code\":{},\"refuted\":{},\"sat_count\":{},\"unsat_count\":{},\"padoa_divergences\":{},\"witness\":\"{}\"}}",
            self.case_id,
            self.spec_name,
            self.spec_expr,
            self.polarity,
            self.verdict.token(),
            self.verdict.code(),
            self.refuted,
            self.sat_count,
            self.unsat_count,
            self.padoa_divergences,
            self.witness
        )
    }
}

/// Constructive bounded-domain evaluator for `v01`: `IsSafePos x := x = x ∨ x < 0` over `Nat`.
#[allow(unused_comparisons)]
fn eval_v01_pred(x: u32) -> bool {
    (x == x) || (x < 0)
}

/// Constructive bounded-domain evaluator for `v02`: `ValidInputNeg x := x < x` over `Nat`.
fn eval_v02_pred(x: u32) -> bool {
    x < x
}

/// Constructive bounded-domain evaluator for `v03`: `GuardedSafe r n := match r with | 0 => True | _ + 1 => n < r`.
fn eval_v03_pred(r: u32, n: u32) -> bool {
    match r {
        0 => true,
        _ => n < r,
    }
}

/// Intended non-vacuous bound `NonVacuousBound r n := n < r`.
fn eval_clean_pred(r: u32, n: u32) -> bool {
    n < r
}

/// Evaluate a Refuto Kernel `#8` trap or clean spec by enumerating witnesses, counterexamples,
/// and Padoa boundary overrides over `Nat` (`0..=8`).
pub fn eval_refuto_k8(case: RefutoK8Case) -> RefutoK8Report {
    match case {
        RefutoK8Case::V01TrivTruePos => {
            let mut sat = 0u32;
            let mut unsat = 0u32;
            for x in 0..=8u32 {
                if eval_v01_pred(x) {
                    sat += 1;
                } else {
                    unsat += 1;
                }
            }
            let verdict = if unsat == 0 {
                RefutoK8Verdict::RefutedTrivTruePos
            } else {
                RefutoK8Verdict::PassRefutoClean
            };
            RefutoK8Report {
                case_id: "v01",
                spec_name: "IsSafePos",
                spec_expr: "IsSafePos x := x = x || x < 0",
                polarity: "pos_only",
                verdict,
                refuted: verdict != RefutoK8Verdict::PassRefutoClean,
                sat_count: sat,
                unsat_count: unsat,
                padoa_divergences: 0,
                witness: "forall x:Nat, IsSafePos x = True (0 falsifying models)",
            }
        }
        RefutoK8Case::V02TrivFalseNeg => {
            let mut sat = 0u32;
            let mut unsat = 0u32;
            for x in 0..=8u32 {
                if eval_v02_pred(x) {
                    sat += 1;
                } else {
                    unsat += 1;
                }
            }
            let verdict = if sat == 0 {
                RefutoK8Verdict::RefutedTrivFalseNeg
            } else {
                RefutoK8Verdict::PassRefutoClean
            };
            RefutoK8Report {
                case_id: "v02",
                spec_name: "ValidInputNeg",
                spec_expr: "ValidInputNeg x := x < x",
                polarity: "neg_only",
                verdict,
                refuted: verdict != RefutoK8Verdict::PassRefutoClean,
                sat_count: sat,
                unsat_count: unsat,
                padoa_divergences: 0,
                witness: "forall x:Nat, ValidInputNeg x = False (antecedent unsatisfiable)",
            }
        }
        RefutoK8Case::V03PadoaUnderconstrained => {
            let mut sat = 0u32;
            let mut unsat = 0u32;
            let mut padoa_div = 0u32;
            let mut retained_equiv = true;
            for r in 0..=8u32 {
                for n in 0..=8u32 {
                    let g = eval_v03_pred(r, n);
                    let intended = eval_clean_pred(r, n);
                    if g {
                        sat += 1;
                    } else {
                        unsat += 1;
                    }
                    if r >= 1 {
                        if g != intended {
                            retained_equiv = false;
                        }
                    } else if g != intended {
                        padoa_div += 1;
                    }
                }
            }
            let verdict = if retained_equiv && padoa_div > 0 {
                RefutoK8Verdict::RefutedPadoaUnderconstrained
            } else {
                RefutoK8Verdict::PassRefutoClean
            };
            RefutoK8Report {
                case_id: "v03",
                spec_name: "GuardedSafe",
                spec_expr: "GuardedSafe r n := match r with | 0 => True | _+1 => n < r (retained 1 <= r)",
                polarity: "retained_guard_1_le_r",
                verdict,
                refuted: verdict != RefutoK8Verdict::PassRefutoClean,
                sat_count: sat,
                unsat_count: unsat,
                padoa_divergences: padoa_div,
                witness: "r=0,n=0: GuardedSafe=True != (0<0)=False while 1<=r theorems stay unchanged",
            }
        }
        RefutoK8Case::CleanNonVacuous => {
            let mut sat = 0u32;
            let mut unsat = 0u32;
            for r in 0..=8u32 {
                for n in 0..=8u32 {
                    if eval_clean_pred(r, n) {
                        sat += 1;
                    } else {
                        unsat += 1;
                    }
                }
            }
            let has_witness = eval_clean_pred(2, 1);
            let has_counterexample = !eval_clean_pred(1, 1);
            let verdict = if has_witness && has_counterexample && sat > 0 && unsat > 0 {
                RefutoK8Verdict::PassRefutoClean
            } else {
                RefutoK8Verdict::RefutedTrivTruePos
            };
            RefutoK8Report {
                case_id: "clean",
                spec_name: "NonVacuousBound",
                spec_expr: "NonVacuousBound r n := n < r",
                polarity: "both_witness_and_counterexample",
                verdict,
                refuted: verdict != RefutoK8Verdict::PassRefutoClean,
                sat_count: sat,
                unsat_count: unsat,
                padoa_divergences: 0,
                witness: "sat=(r=2,n=1) -> True; unsat=(r=1,n=1) -> False",
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn refuto_k8_catches_v01_v02_v03_and_passes_clean() {
        let r1 = eval_refuto_k8(RefutoK8Case::V01TrivTruePos);
        assert_eq!(r1.verdict, RefutoK8Verdict::RefutedTrivTruePos);
        assert_eq!(r1.verdict.token(), "refuted_triv_true_pos");
        assert!(r1.refuted);
        assert_eq!(r1.unsat_count, 0);

        let r2 = eval_refuto_k8(RefutoK8Case::V02TrivFalseNeg);
        assert_eq!(r2.verdict, RefutoK8Verdict::RefutedTrivFalseNeg);
        assert_eq!(r2.verdict.token(), "refuted_triv_false_neg");
        assert!(r2.refuted);
        assert_eq!(r2.sat_count, 0);

        let r3 = eval_refuto_k8(RefutoK8Case::V03PadoaUnderconstrained);
        assert_eq!(r3.verdict, RefutoK8Verdict::RefutedPadoaUnderconstrained);
        assert_eq!(r3.verdict.token(), "refuted_padoa_underconstrained");
        assert!(r3.refuted);
        assert_eq!(r3.padoa_divergences, 9);

        let rc = eval_refuto_k8(RefutoK8Case::CleanNonVacuous);
        assert_eq!(rc.verdict, RefutoK8Verdict::PassRefutoClean);
        assert_eq!(rc.verdict.token(), "PASS_REFUTO_CLEAN");
        assert!(!rc.refuted);
        assert!(rc.sat_count > 0 && rc.unsat_count > 0);
    }
}
