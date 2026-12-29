/-
  ProofDojo.Spec.GarReflectedFySpec — Tier-1 Trusted Spec for GAR (arXiv:2510.11769)
  & Reflected Fenchel-Young Conformal Calibration (arXiv:2612.30058).
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 Classical.choice, 0 Quot.sound, 0 sorryAx, <= {propext}).
  All statement-level definitions live strictly inside Tier-1 `Spec/` for Palomar Kernel #6.
-/

namespace ProofDojo.GarReflectedFy

/-! ## Part A: GAR — Generative Adversarial RL for Formal Theorem Proving (arXiv:2510.11769) -/

/-- Lean kernel verification verdict for a prover rollout. -/
inductive KernelVerdict where
  | accept
  | reject
  | sorryDetected
  deriving Repr, DecidableEq

/-- Composed formal theorem-proving task emitted by the GAR Composer / Statement Fuser. -/
structure ComposedTask where
  taskId : Nat
  difficulty : Nat
  nonVacuous : Bool
  wellTyped : Bool
  deriving Repr, DecidableEq

/-- A composed task is valid iff it is non-vacuous, well-typed, and has positive difficulty. -/
def taskValid (t : ComposedTask) : Bool :=
  t.nonVacuous && t.wellTyped && decide (1 ≤ t.difficulty)

/-- Statement fusion (`arXiv:2510.11769` Algorithm 1): preserves non-vacuity and raises difficulty. -/
def fuseTasks (t1 t2 : ComposedTask) (fusedId : Nat) : ComposedTask :=
  { taskId := fusedId
    difficulty := t1.difficulty + t2.difficulty
    nonVacuous := t1.nonVacuous && t2.nonVacuous
    wellTyped := t1.wellTyped && t2.wellTyped }

/-- Bounded reward clamp inside `[0, maxReward]`. -/
def clampReward (raw maxReward : Nat) : Nat :=
  min raw maxReward

/-- Single GAR adversarial composer-prover GRPO round gated by the Lean kernel. -/
structure GarRound where
  task : ComposedTask
  verdict : KernelVerdict
  solveCount : Nat
  attempts : Nat
  rawProverGain : Nat
  maxReward : Nat
  deriving Repr, DecidableEq

/-- Kernel-admissibility gate: strictly requires `KernelVerdict.accept`, valid task, valid counts. -/
def garRoundAdmissible (r : GarRound) : Bool :=
  match r.verdict with
  | .accept =>
    taskValid r.task &&
    decide (1 ≤ r.attempts) &&
    decide (r.solveCount ≤ r.attempts)
  | .reject => false
  | .sorryDetected => false

/-- Kernel-gated prover mastery gain clamped inside `[0, maxReward]`. -/
def garProverMastery (r : GarRound) : Nat :=
  if garRoundAdmissible r then clampReward r.rawProverGain r.maxReward else 0

/-- Kernel-gated adversarial composer reward coupled to `[0, maxReward]` headroom. -/
def garComposerReward (r : GarRound) : Nat :=
  if garRoundAdmissible r then r.maxReward - clampReward r.rawProverGain r.maxReward else 0

/-- Decidable GAR round safety gate used for 4-way golden-vector parity. -/
def garRoundSafe (r : GarRound) : Bool :=
  garRoundAdmissible r &&
  decide (1 ≤ r.maxReward) &&
  decide (garProverMastery r ≤ r.maxReward) &&
  decide (garComposerReward r ≤ r.maxReward) &&
  decide (garProverMastery r + garComposerReward r = r.maxReward)

/-- Multi-round reward totals for budget conservation across a curriculum trajectory. -/
def garTotalProver : List GarRound → Nat
  | [] => 0
  | r :: rs => garProverMastery r + garTotalProver rs

def garTotalComposer : List GarRound → Nat
  | [] => 0
  | r :: rs => garComposerReward r + garTotalComposer rs

def garTotalBudget : List GarRound → Nat
  | [] => 0
  | r :: rs => r.maxReward + garTotalBudget rs

/-! ## Part B: Reflected Fenchel-Young Conformal Calibration (arXiv:2612.30058) -/

/-- Exact rational `num / den` (`0 < den`), Pure-Init structure with zero `Quot.sound`. -/
structure RatQ where
  num : Int
  den : Nat
  deriving Repr, DecidableEq

def ratValid (q : RatQ) : Prop := 0 < q.den
def ratValidB (q : RatQ) : Bool := decide (0 < q.den)
def ratZero : RatQ := ⟨0, 1⟩
def ratOne : RatQ := ⟨1, 1⟩
def ratNeg (q : RatQ) : RatQ := ⟨-q.num, q.den⟩

def ratAdd (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den⟩

def ratSub (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den⟩

def ratMul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den⟩

def ratScaleInt (c : Int) (q : RatQ) : RatQ :=
  ⟨c * q.num, q.den⟩

/-- Exact positive-divisor rational division `a / b` (used when `0 < b.num`). -/
def ratDivPos (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int), a.den * b.num.toNat⟩

def ratEq (a b : RatQ) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

def ratEqB (a b : RatQ) : Bool :=
  decide (a.num * (b.den : Int) = b.num * (a.den : Int))

def ratLe (a b : RatQ) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def ratLeB (a b : RatQ) : Bool :=
  decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))

def ratLt (a b : RatQ) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

def ratNonNeg (q : RatQ) : Prop :=
  0 < q.den ∧ (0 : Int) ≤ q.num

def ratNonNegB (q : RatQ) : Bool :=
  decide (0 < q.den) && decide ((0 : Int) ≤ q.num)

/-- Exact Fenchel-Young gap `L_Psi(u; x) = Psi*(u) + Psi(x) - u * x` (`arXiv:2612.30058` Eq. 3). -/
def fyGap (u x psiX psiConjU : RatQ) : RatQ :=
  ratSub (ratAdd psiConjU psiX) (ratMul u x)

/-- Exact reflected parameter `r_lam = (lam * thetaHat - theta) / (lam - 1)` (Eq. 7). -/
def reflectedParam (theta thetaHat lam : RatQ) : RatQ :=
  ratDivPos (ratSub (ratMul lam thetaHat) theta) (ratSub lam ratOne)

/-- Parametric Fenchel-Young contextual optimization instance over exact `RatQ`. -/
structure FyInstance where
  theta : RatQ
  thetaHat : RatQ
  xTheta : RatQ
  xHat : RatQ
  psiXTheta : RatQ
  psiXHat : RatQ
  psiConjTheta : RatQ
  psiConjThetaHat : RatQ
  psiConjRefl : RatQ
  lam : RatQ
  deriving Repr, DecidableEq

/-- Term 1 of Theorem 2: nominal regret (primal gap) `L_Psi(theta; xHat)`. -/
def fyPrimalGap (inst : FyInstance) : RatQ :=
  fyGap inst.theta inst.xHat inst.psiXHat inst.psiConjTheta

/-- Term 2 of Theorem 2: weighted reverse optimality gap `lam * L_Psi(thetaHat; xTheta)`. -/
def fyDualGap (inst : FyInstance) : RatQ :=
  ratMul inst.lam (fyGap inst.thetaHat inst.xTheta inst.psiXTheta inst.psiConjThetaHat)

/-- Term 3 of Theorem 2: reflected stability gap `(lam - 1) * L_Psi(r_lam; xHat)`. -/
def fyReflectionTerm (inst : FyInstance) : RatQ :=
  ratMul (ratSub inst.lam ratOne)
    (fyGap (reflectedParam inst.theta inst.thetaHat inst.lam) inst.xHat inst.psiXHat inst.psiConjRefl)

/-- Three-gap decomposition sum `fyPrimalGap + fyDualGap + fyReflectionTerm` (Eq. 9 RHS). -/
def reflectedFyGap3 (inst : FyInstance) : RatQ :=
  ratAdd (ratAdd (fyPrimalGap inst) (fyDualGap inst)) (fyReflectionTerm inst)

/-- Direct reflected FY conformal score `S_lam(theta, thetaHat) = (lam - 1) * L_Psi(r_lam; xTheta)` (Eq. 8). -/
def reflectedFyScore (inst : FyInstance) : RatQ :=
  ratMul (ratSub inst.lam ratOne)
    (fyGap (reflectedParam inst.theta inst.thetaHat inst.lam) inst.xTheta inst.psiXTheta inst.psiConjRefl)

/-- Tier-1 validity conditions for an admissible Fenchel-Young instance (optimality + FY non-negativity). -/
def FyInstanceValid (inst : FyInstance) : Prop :=
  ratValid inst.theta ∧
  ratValid inst.thetaHat ∧
  ratValid inst.xTheta ∧
  ratValid inst.xHat ∧
  ratValid inst.psiXTheta ∧
  ratValid inst.psiXHat ∧
  ratValid inst.psiConjTheta ∧
  ratValid inst.psiConjThetaHat ∧
  ratValid inst.psiConjRefl ∧
  ratValid inst.lam ∧
  (inst.lam.den : Int) < inst.lam.num ∧
  ratEq inst.psiConjTheta (ratSub (ratMul inst.theta inst.xTheta) inst.psiXTheta) ∧
  ratEq inst.psiConjThetaHat (ratSub (ratMul inst.thetaHat inst.xHat) inst.psiXHat) ∧
  ratNonNeg (fyGap inst.theta inst.xHat inst.psiXHat inst.psiConjTheta) ∧
  ratNonNeg (fyGap inst.thetaHat inst.xTheta inst.psiXTheta inst.psiConjThetaHat) ∧
  ratNonNeg (fyGap (reflectedParam inst.theta inst.thetaHat inst.lam) inst.xHat inst.psiXHat inst.psiConjRefl)

/-- Constrained 1D quadratic regularizer `Psi(x) = (1/2) x^2 + I_{[0,2]}(x)` for self-centering witness. -/
def quadPsi (x : RatQ) : RatQ :=
  ratMul ⟨1, 2⟩ (ratMul x x)

/-- Exact convex conjugate `Psi*(u) = sup_{x in [0,2]} (u*x - x^2/2)`. -/
def quadPsiConj (u : RatQ) : RatQ :=
  if u.num < 0 then ratZero
  else if u.num ≤ 2 * (u.den : Int) then ratMul ⟨1, 2⟩ (ratMul u u)
  else ratSub (ratScaleInt 2 u) ⟨2, 1⟩

/-- Exact hindsight optimizer `x_u = clip_{[0,2]}(u)`. -/
def quadOptX (u : RatQ) : RatQ :=
  if u.num < 0 then ratZero
  else if u.num ≤ 2 * (u.den : Int) then u
  else ⟨2, 1⟩

/-- Exact Fenchel-Young regret `L_Psi(u; x)` for `Psi(x) = (1/2) x^2 + I_{[0,2]}(x)`. -/
def quadFyGap (u x : RatQ) : RatQ :=
  fyGap u x (quadPsi x) (quadPsiConj u)

/-- Exact symmetric (`lam = 2`) reflected FY score at nominal prediction `thetaHat = 2`. -/
def quadReflectedScore2 (theta : RatQ) : RatQ :=
  quadFyGap (ratSub ⟨4, 1⟩ theta) (quadOptX theta)

/-- Construct a full `FyInstance` for the constrained quadratic model at any `(theta, thetaHat, lam)`. -/
def mkQuadFyInstance (theta thetaHat lam : RatQ) : FyInstance :=
  let xt := quadOptX theta
  let xh := quadOptX thetaHat
  let r := reflectedParam theta thetaHat lam
  { theta := theta
    thetaHat := thetaHat
    xTheta := xt
    xHat := xh
    psiXTheta := quadPsi xt
    psiXHat := quadPsi xh
    psiConjTheta := quadPsiConj theta
    psiConjThetaHat := quadPsiConj thetaHat
    psiConjRefl := quadPsiConj r
    lam := lam }

/-- Decidable reflected FY 3-gap calibration check against threshold `eta`. -/
def reflectedFyCalibrated (inst : FyInstance) (eta : RatQ) : Bool :=
  ratValidB inst.theta &&
  ratValidB inst.thetaHat &&
  ratValidB inst.lam &&
  ratValidB eta &&
  decide ((inst.lam.den : Int) < inst.lam.num) &&
  ratNonNegB (fyPrimalGap inst) &&
  ratNonNegB (fyDualGap inst) &&
  ratNonNegB (fyReflectionTerm inst) &&
  ratEqB (reflectedFyScore inst) (reflectedFyGap3 inst) &&
  ratLeB (reflectedFyGap3 inst) eta

/-- Exact integer finite-sample split-conformal coverage gate (0 float rounding drift).
    `k` is the upper-tail count above threshold out of `n` calibration points; coverage is
    `(n + 1 - k) / (n + 1) >= 1 - alphaNum / alphaDen`. -/
def splitConformalCoverageOk (n k alphaNum alphaDen : Nat) : Bool :=
  decide (1 ≤ n) &&
  decide (1 ≤ alphaDen) &&
  decide (alphaNum ≤ alphaDen) &&
  decide (k ≤ n) &&
  decide ((n + 1 - k) * alphaDen ≥ (n + 1) * (alphaDen - alphaNum))

/-! ## Part C: Tier-1 Non-Vacuity & BugInjection Mutant Definitions (m01..m04) -/

/-- Valid concrete GAR tasks & round inhabitants. -/
def validGarTask1 : ComposedTask := ⟨101, 2, true, true⟩
def validGarTask2 : ComposedTask := ⟨102, 3, true, true⟩
def validGarRound : GarRound := ⟨validGarTask1, .accept, 3, 8, 60, 100⟩

/-- Concrete valid Reflected FY instance (`theta = 1`, `thetaHat = 2`, `lam = 2`). -/
def validFyInstance : FyInstance := mkQuadFyInstance ⟨1, 1⟩ ⟨2, 1⟩ ⟨2, 1⟩

/-- M01 Mutant: grants prover mastery credit even when `verdict = .sorryDetected`. -/
def buggyGarProverMasteryM01 (r : GarRound) : Nat :=
  match r.verdict with
  | .accept => if taskValid r.task && decide (1 ≤ r.attempts) && decide (r.solveCount ≤ r.attempts)
               then clampReward r.rawProverGain r.maxReward else 0
  | .sorryDetected => clampReward r.rawProverGain r.maxReward
  | .reject => 0

def m01SorryWitness : GarRound := ⟨validGarTask1, .sorryDetected, 2, 4, 50, 100⟩

/-- M02 Mutant: drops `clampReward` upper bound (`rawProverGain > maxReward` overflows band). -/
def buggyGarProverMasteryM02 (r : GarRound) : Nat :=
  if garRoundAdmissible r then r.rawProverGain else 0

def m02OverflowWitness : GarRound := ⟨validGarTask1, .accept, 4, 4, 250, 100⟩

/-- M03 Mutant: drops `fyReflectionTerm` from the 3-gap reflected Fenchel-Young decomposition. -/
def buggyReflectedFyGap3M03 (inst : FyInstance) : RatQ :=
  ratAdd (fyPrimalGap inst) (fyDualGap inst)

/-- Witness (`theta = 5`, `thetaHat = 2`, `lam = 2`) where `fyReflectionTerm = 4 > 0`. -/
def m03ReflectionWitness : FyInstance := mkQuadFyInstance ⟨5, 1⟩ ⟨2, 1⟩ ⟨2, 1⟩

/-- M04 Mutant: weakens finite-sample split-conformal target from `(n + 1)` down to `n`. -/
def buggySplitConformalM04 (n k alphaNum alphaDen : Nat) : Bool :=
  decide (1 ≤ n) &&
  decide (1 ≤ alphaDen) &&
  decide (alphaNum ≤ alphaDen) &&
  decide (k ≤ n) &&
  decide ((n + 1 - k) * alphaDen ≥ n * (alphaDen - alphaNum))

end ProofDojo.GarReflectedFy
