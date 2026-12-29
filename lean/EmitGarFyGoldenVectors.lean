/-
  EmitGarFyGoldenVectors.lean — Deterministic 64-Vector Emitter for GAR + Reflected FY Calibration
  Emits 64 deterministic vectors (32 accept/calibrated + 32 reject/uncalibrated) across:
    - 16 `gar_round` vectors (8 accept, 8 reject)
    - 16 `gar_fusion` vectors (8 accept, 8 reject)
    - 16 `rfy_three_gap` vectors (8 calibrated, 8 uncalibrated)
    - 16 `rfy_conformal` vectors (8 calibrated, 8 uncalibrated)
  Output: `../artifacts/gar_fy_golden_vectors.json` (100% LF).
-/
import ProofDojo

open ProofDojo.GarReflectedFy

def verdictStr : KernelVerdict → String
  | .accept => "accept"
  | .reject => "reject"
  | .sorryDetected => "sorryDetected"

def boolStr (b : Bool) : String :=
  if b then "true" else "false"

def ratReduce (q : RatQ) : RatQ :=
  if q.den == 0 then q
  else
    let g := Nat.gcd q.num.natAbs q.den
    if g == 0 then q
    else ⟨q.num / (g : Int), q.den / g⟩

def jsonStr (s : String) : String :=
  "\"" ++ s ++ "\""

def mkGarRoundJson (id : String) (r : GarRound) : String :=
  let exp := garRoundSafe r
  let pm := garProverMastery r
  let cr := garComposerReward r
  let payload := s!"gar_round|{r.task.taskId}|{r.task.difficulty}|{r.task.nonVacuous}|{r.task.wellTyped}|{verdictStr r.verdict}|{r.solveCount}|{r.attempts}|{r.rawProverGain}|{r.maxReward}"
  "  {\n" ++
  s!"    \"id\": {jsonStr id},\n" ++
  s!"    \"label\": \"gar_round\",\n" ++
  s!"    \"expected\": {boolStr exp},\n" ++
  s!"    \"params\": {jsonStr payload},\n" ++
  s!"    \"prover_mastery\": {pm},\n" ++
  s!"    \"composer_reward\": {cr}\n" ++
  "  }"

def mkGarFusionJson (id : String) (t1 t2 : ComposedTask) (fid : Nat)
    (v : KernelVerdict) (solveCount attempts rawGain maxRew : Nat) : String :=
  let fused := fuseTasks t1 t2 fid
  let r : GarRound := ⟨fused, v, solveCount, attempts, rawGain, maxRew⟩
  let exp := taskValid t1 && taskValid t2 && garRoundSafe r &&
             decide (t1.difficulty ≤ fused.difficulty) &&
             decide (t2.difficulty ≤ fused.difficulty)
  let pm := garProverMastery r
  let cr := garComposerReward r
  let payload := s!"gar_fusion|{t1.taskId}|{t1.difficulty}|{t1.nonVacuous}|{t1.wellTyped}|{t2.taskId}|{t2.difficulty}|{t2.nonVacuous}|{t2.wellTyped}|{fid}|{verdictStr v}|{solveCount}|{attempts}|{rawGain}|{maxRew}"
  "  {\n" ++
  s!"    \"id\": {jsonStr id},\n" ++
  s!"    \"label\": \"gar_fusion\",\n" ++
  s!"    \"expected\": {boolStr exp},\n" ++
  s!"    \"params\": {jsonStr payload},\n" ++
  s!"    \"fused_difficulty\": {fused.difficulty},\n" ++
  s!"    \"prover_mastery\": {pm},\n" ++
  s!"    \"composer_reward\": {cr}\n" ++
  "  }"

def mkRfyThreeGapJson (id : String) (theta thetaHat lam eta : RatQ) : String :=
  let inst := mkQuadFyInstance theta thetaHat lam
  let exp := reflectedFyCalibrated inst eta
  let sc := ratReduce (reflectedFyScore inst)
  let g3 := ratReduce (reflectedFyGap3 inst)
  let gp := ratReduce (fyPrimalGap inst)
  let gd := ratReduce (fyDualGap inst)
  let gr := ratReduce (fyReflectionTerm inst)
  let payload := s!"rfy_three_gap|{theta.num}|{theta.den}|{thetaHat.num}|{thetaHat.den}|{lam.num}|{lam.den}|{eta.num}|{eta.den}"
  "  {\n" ++
  s!"    \"id\": {jsonStr id},\n" ++
  s!"    \"label\": \"rfy_three_gap\",\n" ++
  s!"    \"expected\": {boolStr exp},\n" ++
  s!"    \"params\": {jsonStr payload},\n" ++
  s!"    \"score_num\": {sc.num},\n" ++
  s!"    \"score_den\": {sc.den},\n" ++
  s!"    \"gap3_num\": {g3.num},\n" ++
  s!"    \"gap3_den\": {g3.den},\n" ++
  s!"    \"primal_num\": {gp.num},\n" ++
  s!"    \"primal_den\": {gp.den},\n" ++
  s!"    \"dual_num\": {gd.num},\n" ++
  s!"    \"dual_den\": {gd.den},\n" ++
  s!"    \"refl_num\": {gr.num},\n" ++
  s!"    \"refl_den\": {gr.den}\n" ++
  "  }"

def mkRfyConformalJson (id : String) (n k alphaNum alphaDen : Nat) : String :=
  let exp := splitConformalCoverageOk n k alphaNum alphaDen
  let lhs := (n + 1 - k) * alphaDen
  let rhs := (n + 1) * (alphaDen - alphaNum)
  let payload := s!"rfy_conformal|{n}|{k}|{alphaNum}|{alphaDen}"
  "  {\n" ++
  s!"    \"id\": {jsonStr id},\n" ++
  s!"    \"label\": \"rfy_conformal\",\n" ++
  s!"    \"expected\": {boolStr exp},\n" ++
  s!"    \"params\": {jsonStr payload},\n" ++
  s!"    \"lhs\": {lhs},\n" ++
  s!"    \"rhs\": {rhs}\n" ++
  "  }"

def allGarFyGoldenRows : List String := [
  -- 16 GAR round vectors (8 accept, 8 reject)
  mkGarRoundJson "gar-01-accept-balanced" ⟨⟨101, 2, true, true⟩, .accept, 3, 8, 60, 100⟩,
  mkGarRoundJson "gar-02-accept-zero-prover-gain" ⟨⟨102, 3, true, true⟩, .accept, 0, 8, 0, 100⟩,
  mkGarRoundJson "gar-03-accept-exact-max-reward" ⟨⟨103, 4, true, true⟩, .accept, 8, 8, 100, 100⟩,
  mkGarRoundJson "gar-04-accept-clamped-overflow-m02" ⟨⟨104, 2, true, true⟩, .accept, 4, 4, 250, 100⟩,
  mkGarRoundJson "gar-05-accept-min-difficulty-1" ⟨⟨105, 1, true, true⟩, .accept, 1, 1, 5, 10⟩,
  mkGarRoundJson "gar-06-accept-high-difficulty" ⟨⟨106, 12, true, true⟩, .accept, 7, 16, 45, 80⟩,
  mkGarRoundJson "gar-07-accept-unit-budget" ⟨⟨107, 5, true, true⟩, .accept, 1, 2, 1, 1⟩,
  mkGarRoundJson "gar-08-accept-clamped-huge-raw" ⟨⟨108, 6, true, true⟩, .accept, 2, 4, 9999, 50⟩,
  mkGarRoundJson "gar-09-reject-sorry-detected-m01" ⟨⟨109, 2, true, true⟩, .sorryDetected, 2, 4, 50, 100⟩,
  mkGarRoundJson "gar-10-reject-kernel-reject" ⟨⟨110, 3, true, true⟩, .reject, 0, 4, 40, 100⟩,
  mkGarRoundJson "gar-11-reject-vacuous-task" ⟨⟨111, 3, false, true⟩, .accept, 2, 4, 50, 100⟩,
  mkGarRoundJson "gar-12-reject-ill-typed-task" ⟨⟨112, 3, true, false⟩, .accept, 2, 4, 50, 100⟩,
  mkGarRoundJson "gar-13-reject-zero-difficulty" ⟨⟨113, 0, true, true⟩, .accept, 2, 4, 50, 100⟩,
  mkGarRoundJson "gar-14-reject-zero-attempts" ⟨⟨114, 2, true, true⟩, .accept, 0, 0, 50, 100⟩,
  mkGarRoundJson "gar-15-reject-solve-gt-attempts" ⟨⟨115, 2, true, true⟩, .accept, 5, 4, 50, 100⟩,
  mkGarRoundJson "gar-16-reject-zero-max-reward" ⟨⟨116, 2, true, true⟩, .accept, 2, 4, 10, 0⟩,

  -- 16 GAR fusion vectors (8 accept, 8 reject)
  mkGarFusionJson "fus-01-accept-2-plus-3" ⟨1, 2, true, true⟩ ⟨2, 3, true, true⟩ 201 .accept 4 8 55 100,
  mkGarFusionJson "fus-02-accept-1-plus-1" ⟨3, 1, true, true⟩ ⟨4, 1, true, true⟩ 202 .accept 1 4 20 100,
  mkGarFusionJson "fus-03-accept-clamped-m02" ⟨5, 4, true, true⟩ ⟨6, 5, true, true⟩ 203 .accept 3 4 300 100,
  mkGarFusionJson "fus-04-accept-zero-gain" ⟨7, 3, true, true⟩ ⟨8, 7, true, true⟩ 204 .accept 0 6 0 120,
  mkGarFusionJson "fus-05-accept-exact-cap" ⟨9, 6, true, true⟩ ⟨10, 4, true, true⟩ 205 .accept 6 6 75 75,
  mkGarFusionJson "fus-06-accept-asym-1-20" ⟨11, 1, true, true⟩ ⟨12, 20, true, true⟩ 206 .accept 2 10 33 64,
  mkGarFusionJson "fus-07-accept-mid-band" ⟨13, 8, true, true⟩ ⟨14, 9, true, true⟩ 207 .accept 5 10 50 100,
  mkGarFusionJson "fus-08-accept-unit-cap" ⟨15, 2, true, true⟩ ⟨16, 2, true, true⟩ 208 .accept 1 1 5 1,
  mkGarFusionJson "fus-09-reject-sorry-m01" ⟨17, 2, true, true⟩ ⟨18, 3, true, true⟩ 209 .sorryDetected 2 4 60 100,
  mkGarFusionJson "fus-10-reject-kernel-reject" ⟨19, 2, true, true⟩ ⟨20, 3, true, true⟩ 210 .reject 1 4 60 100,
  mkGarFusionJson "fus-11-reject-t1-vacuous" ⟨21, 2, false, true⟩ ⟨22, 3, true, true⟩ 211 .accept 2 4 60 100,
  mkGarFusionJson "fus-12-reject-t2-vacuous" ⟨23, 2, true, true⟩ ⟨24, 3, false, true⟩ 212 .accept 2 4 60 100,
  mkGarFusionJson "fus-13-reject-t1-zero-diff" ⟨25, 0, true, true⟩ ⟨26, 3, true, true⟩ 213 .accept 2 4 60 100,
  mkGarFusionJson "fus-14-reject-t2-ill-typed" ⟨27, 2, true, true⟩ ⟨28, 3, true, false⟩ 214 .accept 2 4 60 100,
  mkGarFusionJson "fus-15-reject-zero-attempts" ⟨29, 2, true, true⟩ ⟨30, 3, true, true⟩ 215 .accept 0 0 60 100,
  mkGarFusionJson "fus-16-reject-zero-budget" ⟨31, 2, true, true⟩ ⟨32, 3, true, true⟩ 216 .accept 2 4 60 0,

  -- 16 Reflected Fenchel-Young 3-gap calibration vectors (8 calibrated, 8 uncalibrated)
  mkRfyThreeGapJson "rfy-01-cal-exact-zero" ⟨2, 1⟩ ⟨2, 1⟩ ⟨2, 1⟩ ⟨2, 1⟩,
  mkRfyThreeGapJson "rfy-02-cal-theta1-score3half" ⟨1, 1⟩ ⟨2, 1⟩ ⟨2, 1⟩ ⟨2, 1⟩,
  mkRfyThreeGapJson "rfy-03-cal-theta9tenths-witness" ⟨9, 10⟩ ⟨2, 1⟩ ⟨2, 1⟩ ⟨2, 1⟩,
  mkRfyThreeGapJson "rfy-04-cal-theta3-refl-pos-m03" ⟨3, 1⟩ ⟨2, 1⟩ ⟨2, 1⟩ ⟨2, 1⟩,
  mkRfyThreeGapJson "rfy-05-cal-theta4-boundary" ⟨4, 1⟩ ⟨2, 1⟩ ⟨2, 1⟩ ⟨2, 1⟩,
  mkRfyThreeGapJson "rfy-06-cal-interior-lam2" ⟨1, 1⟩ ⟨1, 1⟩ ⟨2, 1⟩ ⟨1, 2⟩,
  mkRfyThreeGapJson "rfy-07-cal-lam3-interior" ⟨3, 2⟩ ⟨1, 1⟩ ⟨3, 1⟩ ⟨2, 1⟩,
  mkRfyThreeGapJson "rfy-08-cal-lam3half-refl" ⟨5, 2⟩ ⟨2, 1⟩ ⟨3, 2⟩ ⟨2, 1⟩,
  mkRfyThreeGapJson "rfy-09-uncal-theta5-m03-witness" ⟨5, 1⟩ ⟨2, 1⟩ ⟨2, 1⟩ ⟨2, 1⟩,
  mkRfyThreeGapJson "rfy-10-uncal-theta12-selfcenter" ⟨12, 1⟩ ⟨2, 1⟩ ⟨2, 1⟩ ⟨2, 1⟩,
  mkRfyThreeGapJson "rfy-11-uncal-theta0-score6" ⟨0, 1⟩ ⟨2, 1⟩ ⟨2, 1⟩ ⟨2, 1⟩,
  mkRfyThreeGapJson "rfy-12-uncal-theta-neg1" ⟨-1, 1⟩ ⟨2, 1⟩ ⟨2, 1⟩ ⟨2, 1⟩,
  mkRfyThreeGapJson "rfy-13-uncal-tight-eta" ⟨1, 1⟩ ⟨2, 1⟩ ⟨2, 1⟩ ⟨1, 1⟩,
  mkRfyThreeGapJson "rfy-14-uncal-lam-eq-1-invalid" ⟨1, 1⟩ ⟨2, 1⟩ ⟨1, 1⟩ ⟨2, 1⟩,
  mkRfyThreeGapJson "rfy-15-uncal-lam-lt-1-invalid" ⟨1, 1⟩ ⟨2, 1⟩ ⟨1, 2⟩ ⟨2, 1⟩,
  mkRfyThreeGapJson "rfy-16-uncal-eta-neg-invalid" ⟨2, 1⟩ ⟨2, 1⟩ ⟨2, 1⟩ ⟨-1, 1⟩,

  -- 16 Split-conformal finite-sample coverage vectors (8 calibrated, 8 uncalibrated)
  mkRfyConformalJson "conf-01-cal-n19-k2-a10pct" 19 2 1 10,
  mkRfyConformalJson "conf-02-cal-n19-k1-a10pct" 19 1 1 10,
  mkRfyConformalJson "conf-03-cal-n9-k1-a10pct" 9 1 1 10,
  mkRfyConformalJson "conf-04-cal-n99-k10-a10pct" 99 10 1 10,
  mkRfyConformalJson "conf-05-cal-n19-k1-a5pct" 19 1 1 20,
  mkRfyConformalJson "conf-06-cal-n99-k5-a5pct" 99 5 1 20,
  mkRfyConformalJson "conf-07-cal-n1-k0-a5pct" 1 0 1 20,
  mkRfyConformalJson "conf-08-cal-n39-k2-a5pct" 39 2 1 20,
  mkRfyConformalJson "conf-09-uncal-n9-k1-a5pct-m04" 9 1 1 20,
  mkRfyConformalJson "conf-10-uncal-n19-k2-a5pct-m04" 19 2 1 20,
  mkRfyConformalJson "conf-11-uncal-n19-k3-a10pct" 19 3 1 10,
  mkRfyConformalJson "conf-12-uncal-n9-k2-a10pct" 9 2 1 10,
  mkRfyConformalJson "conf-13-uncal-n0-invalid" 0 0 1 10,
  mkRfyConformalJson "conf-14-uncal-aden0-invalid" 19 1 1 0,
  mkRfyConformalJson "conf-15-uncal-anum-gt-aden" 19 1 11 10,
  mkRfyConformalJson "conf-16-uncal-k-gt-n" 19 20 1 10
]

def main : IO Unit := do
  let json := "[\n" ++ String.intercalate ",\n" allGarFyGoldenRows ++ "\n]\n"
  IO.FS.writeFile "../artifacts/gar_fy_golden_vectors.json" json
  IO.println s!"emitted_gar_fy_vectors={allGarFyGoldenRows.length}"
