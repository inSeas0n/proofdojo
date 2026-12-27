/-
  EmitGoldenVectors.lean — Deterministic WireJson.Golden Emitter for C3/A Diffo Parity
  Emits 48 deterministic accept/reject/boundary/exploit vectors across all 4 kernels.
-/
import Vendor.ConstellationCoreSingle
import ProofDojo

open ConstellationCore.WireJson
open ConstellationCore.WireJson.Golden
open ProofDojo.Pedagogy
open ProofDojo.Labs.OsLandlock
open ProofDojo.Labs.CryptoFrost
open ProofDojo.Labs.DecentMls

def mkPedRow (id : String) (p b : Bool) (r m : Nat) : GoldenVector :=
  let exp := awardMastery p b r m
  let payload := jStr s!"ped|{p}|{b}|{r}|{m}"
  mkRow id "pedagogy_mastery" exp payload

def mkZpdRow (id : String) (st : LearnerState) (l : LessonNode) : GoldenVector :=
  let exp := inZpdFrontier st l
  let mStr := String.intercalate "," (st.mastered.map toString)
  let rStr := String.intercalate "," (st.retentionBps.map (fun kv => s!"{kv.1}:{kv.2}"))
  let pStr := String.intercalate "," (l.prereqs.map toString)
  let payload := jStr s!"zpd|{mStr}|{rStr}|{l.id}|{pStr}|{l.minRetentionBps}"
  mkRow id "pedagogy_zpd" exp payload

def mkOsRow (id : String) (parent rule knownAbi dst : Nat) : GoldenVector :=
  let exp := landlockTransitionSafe parent rule knownAbi dst
  let payload := jStr s!"os|{parent}|{rule}|{knownAbi}|{dst}"
  mkRow id "os_landlock" exp payload

def mkFrostRow (id : String) (t n : Nat) (shares : List PartialShare)
    (bindOk : Bool) (ns : NonceState) : GoldenVector :=
  let exp := frostAggregateSafe t n shares bindOk ns
  let sStr := String.intercalate "," (shares.map (fun s => s!"{s.signerId}:{s.valid}"))
  let nStr := match ns with | .fresh => "fresh" | .consumed => "consumed" | .zeroized => "zeroized"
  let payload := jStr s!"frost|{t}|{n}|{sStr}|{bindOk}|{nStr}"
  mkRow id "crypto_frost" exp payload

def mkMlsRow (id : String) (c : MlsCommit) : GoldenVector :=
  let exp := mlsCommitSafe c
  let payload := jStr s!"mls|{c.epochBefore}|{c.epochAfter}|{c.nLeaves}|{c.targetNodeIdx}|{c.parentHashValid}|{c.oldEpochZeroized}|{c.freshLeafEntropy}|{c.singleCommitWinner}"
  mkRow id "decent_mls" exp payload

def allGoldenVectors : List GoldenVector := [
  -- 12 Pedagogy & ZPD vectors (accept, reject, boundary)
  mkPedRow "ped-01-accept-exact" true true 8500 8500,
  mkPedRow "ped-02-accept-high" true true 9800 8500,
  mkPedRow "ped-03-reject-no-proof" false true 9500 8500,
  mkPedRow "ped-04-reject-no-bug" true false 9500 8500,
  mkPedRow "ped-05-reject-low-ret" true true 8499 8500,
  mkPedRow "ped-06-reject-zero-ret" true true 0 1,
  mkZpdRow "zpd-01-root-open" ⟨[], []⟩ ⟨1, 0, [], 8500⟩,
  mkZpdRow "zpd-02-root-already-mastered" ⟨[1], [(1, 9500)]⟩ ⟨1, 0, [], 8500⟩,
  mkZpdRow "zpd-03-prereq-ready" ⟨[1], [(1, 9000)]⟩ ⟨2, 1, [1], 8500⟩,
  mkZpdRow "zpd-04-prereq-decayed" ⟨[1], [(1, 8000)]⟩ ⟨2, 1, [1], 8500⟩,
  mkZpdRow "zpd-05-missing-prereq" ⟨[1], [(1, 9500)]⟩ ⟨3, 2, [1, 2], 8500⟩,
  mkZpdRow "zpd-06-two-prereqs-ready" ⟨[1, 2], [(1, 9200), (2, 8600)]⟩ ⟨3, 2, [1, 2], 8500⟩,

  -- 12 OS Landlock vectors (accept, reject, ABI boundary, escalation exploit)
  mkOsRow "os-01-accept-intersect" 15 7 15 3,
  mkOsRow "os-02-accept-exact-same" 7 7 15 7,
  mkOsRow "os-03-accept-zero-child" 15 0 15 0,
  mkOsRow "os-04-reject-dst-escalates" 15 7 15 15,
  mkOsRow "os-05-reject-h1-escalation" 1 3 15 3,
  mkOsRow "os-06-accept-h1-confined" 1 3 15 1,
  mkOsRow "os-07-accept-abi-strips-unknown" 31 63 15 7,
  mkOsRow "os-08-reject-dst-uses-stripped-abi" 31 63 15 16,
  mkOsRow "os-09-accept-nested-narrow" 255 85 255 17,
  mkOsRow "os-10-reject-nested-crossbit" 255 85 255 170,
  mkOsRow "os-11-accept-single-bit" 8 8 8 8,
  mkOsRow "os-12-reject-zero-abi-nonzero-dst" 15 15 0 1,

  -- 12 Crypto FROST vectors (threshold, duplicates, binding, nonce reuse, abort)
  mkFrostRow "frost-01-accept-2of3" 2 3 [⟨1, true⟩, ⟨2, true⟩] true .fresh,
  mkFrostRow "frost-02-accept-3of3" 3 3 [⟨1, true⟩, ⟨2, true⟩, ⟨3, true⟩] true .fresh,
  mkFrostRow "frost-03-reject-t0" 0 3 [⟨1, true⟩] true .fresh,
  mkFrostRow "frost-04-reject-t-gt-n" 4 3 [⟨1, true⟩, ⟨2, true⟩, ⟨3, true⟩, ⟨4, true⟩] true .fresh,
  mkFrostRow "frost-05-reject-under-threshold" 3 5 [⟨1, true⟩, ⟨2, true⟩] true .fresh,
  mkFrostRow "frost-06-reject-dup-signer" 2 3 [⟨1, true⟩, ⟨1, true⟩] true .fresh,
  mkFrostRow "frost-07-reject-no-binding" 2 3 [⟨1, true⟩, ⟨2, true⟩] false .fresh,
  mkFrostRow "frost-08-reject-consumed-nonce" 2 3 [⟨1, true⟩, ⟨2, true⟩] true .consumed,
  mkFrostRow "frost-09-reject-zeroized-nonce" 2 3 [⟨1, true⟩, ⟨2, true⟩] true .zeroized,
  mkFrostRow "frost-10-reject-h2-exploit" 2 3 [⟨1, true⟩, ⟨2, true⟩] false .consumed,
  mkFrostRow "frost-11-reject-bad-share-abort" 2 3 [⟨1, true⟩, ⟨2, false⟩] true .fresh,
  mkFrostRow "frost-12-accept-1of1-single" 1 1 [⟨7, true⟩] true .fresh,

  -- 12 Decentralized MLS TreeKEM vectors (tree bounds, parent-hash, FS, PCS, single-commit)
  mkMlsRow "mls-01-accept-4leaf-root" ⟨0, 1, 4, 3, true, true, true, true⟩,
  mkMlsRow "mls-02-accept-1leaf-idx0" ⟨5, 6, 1, 0, true, true, true, true⟩,
  mkMlsRow "mls-03-accept-max-node-idx" ⟨10, 11, 8, 14, true, true, true, true⟩,
  mkMlsRow "mls-04-reject-zero-leaves" ⟨0, 1, 0, 0, true, true, true, true⟩,
  mkMlsRow "mls-05-reject-node-oob" ⟨10, 11, 8, 15, true, true, true, true⟩,
  mkMlsRow "mls-06-reject-epoch-stall" ⟨7, 7, 4, 3, true, true, true, true⟩,
  mkMlsRow "mls-07-reject-epoch-skip" ⟨7, 9, 4, 3, true, true, true, true⟩,
  mkMlsRow "mls-08-reject-epoch-rollback" ⟨7, 6, 4, 3, true, true, true, true⟩,
  mkMlsRow "mls-09-reject-bad-parent-hash" ⟨7, 8, 4, 3, false, true, true, true⟩,
  mkMlsRow "mls-10-reject-no-fs-erasure" ⟨7, 8, 4, 3, true, false, true, true⟩,
  mkMlsRow "mls-11-reject-no-pcs-entropy" ⟨7, 8, 4, 3, true, true, false, true⟩,
  mkMlsRow "mls-12-reject-split-commit" ⟨7, 8, 4, 3, true, true, true, false⟩
]

def main : IO Unit := do
  let json := renderGoldenVectorsJson allGoldenVectors ++ "\n"
  IO.FS.writeFile "../artifacts/golden_vectors.json" json
  IO.println s!"emitted_vectors={allGoldenVectors.length}"
