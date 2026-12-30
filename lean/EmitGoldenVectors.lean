/-
  EmitGoldenVectors.lean — Deterministic WireJson.Golden Emitter for C3/A Diffo Parity
  Emits 210 deterministic accept/reject/boundary/exploit vectors across Pedagogy + Labs 1-5, 7-15
  (including 8 4-way Pillar-53 `pcek_v1_cases`, 16 6-pillar `pcek_bundle`, 4 `pcek_vm_cases`,
  6 `pcek_merkle_ed25519`, 6 `pcek_triplejail_palomar8`, and 8 Pillar-54 `pqc_attest_cases` vectors).
  (Paired with 64 GAR + Reflected FY vectors in `EmitGarFyGoldenVectors.lean` -> 274 total.)
-/
import Vendor.ConstellationCoreSingle
import ProofDojo

open ConstellationCore.WireJson
open ConstellationCore.WireJson.Golden
open ConstellationCore.VeriWorldControl
open ProofDojo.Pedagogy
open ProofDojo.Labs.OsLandlock
open ProofDojo.Labs.CryptoFrost
open ProofDojo.Labs.DecentMls
open ProofDojo.Labs.OsEbpfAlu32
open ProofDojo.Labs.DecentBftQuorum
open ProofDojo.Labs.OsRealmWasi
open ProofDojo.Labs.DecentC2spPeerDas
open ProofDojo.Labs.LearningRlvrZpd
open ProofDojo.Labs.VeriWorldControl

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

def mkEbpfRow (id : String) (b : RegBounds32) (addImm bufLen : Nat) : GoldenVector :=
  let exp := ebpfAlu32AccessSafe b addImm bufLen
  let payload := jStr s!"ebpf|{b.u32Min}|{b.u32Max}|{b.s32Min}|{b.s32Max}|{addImm}|{bufLen}"
  mkRow id "os_ebpf_alu32" exp payload

def mkBftRow (id : String) (n f q1 q2 : Nat) : GoldenVector :=
  let exp := bftQuorumSafe n f q1 q2
  let payload := jStr s!"bft|{n}|{f}|{q1}|{q2}"
  mkRow id "decent_bft_quorum" exp payload

def mkRealmRow (id : String) (r : RealmWasiState) : GoldenVector :=
  let exp := realmWasiAdmit r
  let payload := jStr s!"realm|{r.rimMatches}|{r.remChainValid}|{r.debugDisabled}|{r.hostAliasCount}|{r.wasiParent}|{r.wasiRequested}|{r.wasiGranted}|{r.ambientFdCount}"
  mkRow id "os_realm_wasi" exp payload

def mkC2spRow (id : String) (d : C2spPeerDasState) : GoldenVector :=
  let exp := c2spPeerDasAdmit d
  let payload := jStr s!"c2sp|{d.witnessCount}|{d.byzantineBound}|{d.quorumThreshold}|{d.cosigCount}|{d.leafPrefix}|{d.nodePrefix}|{d.prevTreeSize}|{d.nextTreeSize}|{d.consistencyValid}|{d.dasDataCols}|{d.dasWithheldCols}|{d.dasSamples}|{d.dasMinSamples}"
  mkRow id "decent_c2sp_peerdas" exp payload

def mkRlvrZpdRow (id : String) (l : RlvrEProcessState) (t : TeachingZpdState) : GoldenVector :=
  let exp := rlvrZpdMasteryAdmit l t
  let payload := jStr s!"rlvrzpd|{l.verifierBacked}|{l.mutantKilled}|{l.kernel6Clean}|{l.scale}|{l.invAlpha}|{l.wealthPrev}|{l.rawEValue}|{t.dagAcyclic}|{t.prereqMask}|{t.masteredMask}|{t.learnerTheta}|{t.itemDifficulty}|{t.zpdHalfWidth}|{t.mutantRepaired}|{t.answerNotLeaked}"
  mkRow id "learning_rlvr_zpd" exp payload

def mkVwcRow (id : String) (b : VeriWorldBundle) : GoldenVector :=
  let exp := veriWorldControlAdmit b
  let o := b.os
  let c := b.crypto
  let d := b.decent
  let l := b.learning
  let t := b.teaching
  let s := b.oss
  let payload := jStr s!"vwc|{o.capMask}|{o.maxRetries}|{o.denials}|{o.halted}|{o.cleanRoot}|{o.liveRoot}|{o.dirtyCaps}|{b.allowMask}|{b.reqMask}|{c.epoch}|{c.chunksReceived}|{c.chunksTotal}|{c.freshKemEntropy}|{c.oldSlotZeroized}|{c.dhCompromisedByQuantum}|{c.priorStateStolen}|{c.macTagOk}|{c.advKnowsKey}|{b.msgEpoch}|{d.pqcSigBytes}|{d.leafDigestBytes}|{d.maxLeafBytes}|{d.oldTreeSize}|{d.newTreeSize}|{d.prefixConsistent}|{d.validatorCount}|{d.maxByzantine}|{d.witnessCount}|{d.duplicateWitnesses}|{l.wakeFixes}|{l.wakeRegressions}|{l.anchorBefore}|{l.anchorAfter}|{l.mdlBefore}|{l.penaltyBefore}|{l.mdlAfter}|{l.penaltyAfter}|{t.errorMeasureBefore}|{t.errorMeasureAfter}|{t.stepsRemaining}|{t.hintLevel}|{t.fullProofLevel}|{t.answerLeaked}|{s.buildHashA}|{s.buildHashB}|{s.sorryCount}|{s.customAxiomCount}|{s.nativeDecideCount}|{s.comparatorPinned}"
  mkRow id "veriworld_control" exp payload

def mkCoopRow (id : String) (b : ConstellationCore.CoopPoolReciprocity.V400SuperConvergenceBundle) : GoldenVector :=
  let exp := ConstellationCore.CoopPoolReciprocity.v400SuperConvergenceAdmit b
  let ws := String.intercalate "," (b.sybilWeights.map toString)
  let r := b.rcpt
  let k6 := b.k6Inputs
  let k7 := b.k7State
  let payload := jStr s!"coop|{b.memUsed}|{b.memCap}|{b.hostWrites}|{b.landlockRo}|{r.taskDigest}|{r.verifiedDigest}|{r.kernelVerified}|{r.axiomsClean}|{r.baseCredit}|{r.advisorScore}|{r.advisorHint}|{b.workers}|{b.work}|{b.overhead}|{b.rewardPool}|{b.poolDenom}|{ws}|{b.oldMastery}|{b.newMastery}|{b.cltIntrinsic}|{b.cltExtraneous}|{b.cltGermane}|{b.cltCap}|{b.peekCount}|{k6.targetThms}|{k6.checkedThms}|{k6.missingThms}|{k6.axiomStubs}|{k6.incompleteCount}|{k6.forbiddenAxioms}|{k6.smuggledCount}|{k6.betaKernelNum}|{k6.betaKernelDen}|{k6.betaCapNum}|{k6.betaCapDen}|{k7.phase1PreImportPassed}|{k7.phase2CompiledScanned}|{k7.trustCriticalViolations}|{k7.forbiddenAxioms}|{k7.missingTargets}|{k7.advisorVerdict}|{k7.advisorConfidence}"
  mkRow id "decent_coop_pool" exp payload

def mkCertMpcRow (id : String)
    (osInp : ConstellationCore.CertKernelMPC.OsCaseInput)
    (crInp : ConstellationCore.CertKernelMPC.CryptoSpdzInput)
    (dcInp : ConstellationCore.CertKernelMPC.DecentEconInput) : GoldenVector :=
  let exp :=
    ConstellationCore.CertKernelMPC.osCaseAdmit osInp &&
    ConstellationCore.CertKernelMPC.cryptoSpdzAdmit crInp &&
    ConstellationCore.CertKernelMPC.decentEconAdmit dcInp
  let nodesStr := String.intercalate ","
    (osInp.cdtNodes.map (fun n => s!"{n.id}:{n.parentId}:{n.rights}:{n.alive}"))
  let payload := jStr s!"certmpc|{osInp.mfdAllowSealing}|{osInp.sealMask}|{osInp.payloadLen}|{osInp.maxLen}|{osInp.parentRights}|{osInp.mintMask}|{osInp.claimedChildRights}|{osInp.revokeTarget}|{nodesStr}|{osInp.parentFrame.base}:{osInp.parentFrame.size}|{osInp.childFrameA.base}:{osInp.childFrameA.size}|{osInp.childFrameB.base}:{osInp.childFrameB.size}|{crInp.a}|{crInp.b}|{crInp.c}|{crInp.x}|{crInp.y}|{crInp.alpha}|{crInp.openedVal}|{crInp.openedMac}|{crInp.pqValid}|{crInp.classicalValid}|{crInp.domainBound}|{crInp.pqTranscriptHash}|{crInp.classicalTranscriptHash}|{dcInp.trueVal}|{dcInp.altBid}|{dcInp.wOtherOut}|{dcInp.wOtherIn}|{dcInp.bond}|{dcInp.bribe}|{dcInp.pNum}|{dcInp.pDen}"
  mkRow id "cert_mpc_cdt" exp payload

def mkCveSessRow (id : String)
    (a : ConstellationCore.RealCodeCvePedagogy.CveDrillAttempt)
    (s : ConstellationCore.RealCodeCvePedagogy.OuterFringeSchedule) : GoldenVector :=
  let exp := ConstellationCore.RealCodeCvePedagogy.realCodeCveSessionAdmit a s
  let cr := a.commitReveal
  let payload := jStr s!"cvesess|{cr.commitRound}|{cr.revealRound}|{cr.attemptCommitDigest}|{cr.expectedCommitDigest}|{cr.preCommitHintPeeks}|{cr.mutantKilled}|{cr.rawMasteryDelta}|{cr.maxMasteryDelta}|{cr.cltLoad}|{cr.cltBudget}|{a.sorryCount}|{a.bugClassCode}|{a.expectedBugClassCode}|{a.pillarPatchOk}|{s.prereqMask}|{s.masteredMask}|{s.targetSkillBit}|{s.calN}|{s.alphaNum}|{s.alphaDen}|{s.pHatBps}|{s.pLoBps}|{s.pHiBps}|{s.zpdMinBps}|{s.zpdMaxBps}"
  mkRow id "real_code_cve_session" exp payload

def mkCveIoUringRow (id : String) (ring head tail capLen capTag : Nat) : GoldenVector :=
  let exp := ConstellationCore.RealCodeCvePedagogy.ioUringCheriOk ring head tail capLen capTag
  mkRow id "real_code_cve_pillars" exp (jStr s!"cve_iouring|{ring}|{head}|{tail}|{capLen}|{capTag}")

def mkCveOpenMlsRow (id : String) (ph rat : Bool) (zom e0 e1 : Nat) : GoldenVector :=
  let exp := ConstellationCore.RealCodeCvePedagogy.openMlsTreeKemOk ph rat zom e0 e1
  mkRow id "real_code_cve_pillars" exp (jStr s!"cve_openmls|{ph}|{rat}|{zom}|{e0}|{e1}")

def mkCveCometBftRow (id : String) (n f q1 q2 lt it : Nat) : GoldenVector :=
  let exp := ConstellationCore.RealCodeCvePedagogy.cometBftQuorumMerkleOk n f q1 q2 lt it
  mkRow id "real_code_cve_pillars" exp (jStr s!"cve_cometbft|{n}|{f}|{q1}|{q2}|{lt}|{it}")

def mkCveFsrsRow (id : String) (t1 t2 r1 r2 stab lo hi : Nat) : GoldenVector :=
  let exp := ConstellationCore.RealCodeCvePedagogy.fsrsRetrievabilityOk t1 t2 r1 r2 stab lo hi
  mkRow id "real_code_cve_pillars" exp (jStr s!"cve_fsrs|{t1}|{t2}|{r1}|{r2}|{stab}|{lo}|{hi}")

def mkCveTufRow (id : String) (pVer nVer expTs nowTs : Nat) (pin : Bool) : GoldenVector :=
  let exp := ConstellationCore.RealCodeCvePedagogy.tufSnapshotPinOk pVer nVer expTs nowTs pin
  mkRow id "real_code_cve_pillars" exp (jStr s!"cve_tuf|{pVer}|{nVer}|{expTs}|{nowTs}|{pin}")

def mkPcekV1OsRow (id : String) (s : ConstellationCore.ProofCarryingExecKernel.OsSandboxState) : GoldenVector :=
  let exp := ConstellationCore.ProofCarryingExecKernel.osSandboxAdmit s
  let payload := jStr s!"pcek_os|{s.seals}|{s.parentCapMask}|{s.childCapMask}|{s.requestedCapMask}|{s.noNewPrivs}|{s.seccompEnabled}|{s.deniedSyscallsBlocked}|{s.sealedWriteDenied}"
  mkRow id "pcek_v1_cases" exp payload

def mkPcekV1ShaAbcRow : GoldenVector :=
  let d := ConstellationCore.CryptoPrim.sha256Bytes [97, 98, 99]
  let words := [d.h0, d.h1, d.h2, d.h3, d.h4, d.h5, d.h6, d.h7]
  let expectedWords : List Nat :=
    [0xba7816bf, 0x8f01cfea, 0x414140de, 0x5dae2223, 0xb00361a3, 0x96177a9c, 0xb410ff61, 0xf20015ad]
  let exp := decide (words = expectedWords)
  mkRow "pcek-sha-07-fips180-4-abc" "pcek_v1_cases" exp
    (jStr "pcek_sha|abc|ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")

def mkPcekV1DomShaAbcRow : GoldenVector :=
  let domWords := ConstellationCore.ProofCarryingExecKernel.pcekDomainHash [97, 98, 99]
  let rawD := ConstellationCore.CryptoPrim.sha256Bytes [97, 98, 99]
  let rawWords := [rawD.h0, rawD.h1, rawD.h2, rawD.h3, rawD.h4, rawD.h5, rawD.h6, rawD.h7]
  let explicitD := ConstellationCore.CryptoPrim.sha256Bytes [80, 67, 69, 75, 95, 86, 49, 0, 97, 98, 99]
  let explicitWords := [explicitD.h0, explicitD.h1, explicitD.h2, explicitD.h3, explicitD.h4, explicitD.h5, explicitD.h6, explicitD.h7]
  let exp := decide (domWords = explicitWords) && decide (domWords ≠ rawWords)
  mkRow "pcek-sha-08-domain-pcek-v1-abc" "pcek_v1_cases" exp (jStr "pcek_domsha|abc")

def mkPcekBundleRow (id : String) (b : ConstellationCore.ProofCarryingExecKernel.PcekBundle) : GoldenVector :=
  let exp := ConstellationCore.ProofCarryingExecKernel.pcekBundleAdmit b
  let o := b.os
  let c := b.crypto
  let t := b.tlog
  let l := b.learning
  let g := b.teaching
  let s := b.oss
  let payload := jStr s!"pcek_bundle|{o.seals}|{o.parentCapMask}|{o.childCapMask}|{o.requestedCapMask}|{o.noNewPrivs}|{o.seccompEnabled}|{o.deniedSyscallsBlocked}|{o.sealedWriteDenied}|{c.sigLen}|{c.pubKeyLen}|{c.domainTagOk}|{c.sCanonical}|{c.pointOnCurve}|{c.cofactorClear}|{c.ed25519Verified}|{c.digestMatches}|{t.oldTreeSize}|{t.newTreeSize}|{t.leafIndex}|{t.totalWitnesses}|{t.maxByzantine}|{t.signedDistinctWitnesses}|{t.duplicateWitnessCount}|{t.consistencyProofValid}|{t.inclusionProofValid}|{t.merkleLeafTag}|{t.merkleInnerTag}|{t.allSigsValid}|{l.prereqMask}|{l.masteredMask}|{l.targetBit}|{l.stabBeforeBps}|{l.stabAfterBps}|{l.retBps}|{l.gainBps}|{l.recalled}|{g.counterexampleTriggered}|{g.counterexampleWitnessHash}|{g.counterexampleRound}|{g.proofCreditRound}|{g.solutionLeaked}|{g.hintTier}|{g.maxHintTier}|{g.learnerRateBps}|{g.zpdMinBps}|{g.zpdMaxBps}|{g.rawCredit}|{g.maxCredit}|{s.k1To5Passed}|{s.k6SmuggledCount}|{s.k7InitHits}|{s.k7TrustCriticalViolations}|{s.dualTcbBps}|{s.mutantsCaught}|{s.mutantsTotal}|{s.externalDeps}"
  mkRow id "pcek_bundle" exp payload

def mkPcekVmRow (id progName : String) (prog : List ConstellationCore.ProofCarryingExecKernel.PcekOp)
    (fuel expVal expSteps : Nat) : GoldenVector :=
  let exp := decide (ConstellationCore.ProofCarryingExecKernel.pcekVmExec prog fuel = .ok expVal expSteps)
  mkRow id "pcek_vm_cases" exp (jStr s!"pcek_vm|{progName}|{fuel}|{expVal}|{expSteps}")

def mkPcekTripleJailRow (id : String) (s : ConstellationCore.ProofCarryingExecKernel.OsTripleJailState) : GoldenVector :=
  let exp := ConstellationCore.ProofCarryingExecKernel.osTripleJailAdmit s
  let b := s.base
  let payload := jStr s!"pcek_triplejail|{b.seals}|{b.parentCapMask}|{b.childCapMask}|{b.requestedCapMask}|{b.noNewPrivs}|{b.seccompEnabled}|{b.deniedSyscallsBlocked}|{b.sealedWriteDenied}|{s.landlockFsRestricted}|{s.sealedCodeMmapReadOnly}"
  mkRow id "pcek_triplejail_palomar8" exp payload

def mkPcekPalomar8Row (id : String) (o : ConstellationCore.ProofCarryingExecKernel.OssPalomar8State) : GoldenVector :=
  let exp := ConstellationCore.ProofCarryingExecKernel.ossPalomar8Admit o
  let b := o.base
  let payload := jStr s!"pcek_palomar8|{b.k1To5Passed}|{b.k6SmuggledCount}|{b.k7InitHits}|{b.k7TrustCriticalViolations}|{b.dualTcbBps}|{b.mutantsCaught}|{b.mutantsTotal}|{b.externalDeps}|{o.k8RefutoVacuityCount}"
  mkRow id "pcek_triplejail_palomar8" exp payload

def mkPqcAttestRow (id : String) (b : ConstellationCore.ProofCarryingPqcAttest.PqcAttestMasterBundle) : GoldenVector :=
  let exp := ConstellationCore.ProofCarryingPqcAttest.pqcMasterBundleAdmit b
  let a := b.attest
  let s := b.socratic
  let ekStr := String.intercalate "," (b.ekCoeffs.map toString)
  let payload := jStr s!"pqc_attest|{a.subjectsDigestOk}|{a.dsseEd25519Ok}|{a.rfc6962MerkleOk}|{a.maxByzantine}|{a.totalWitnesses}|{a.validDistinctSigners}|{a.duplicateSigners}|{a.palomar8Passed}|{a.k8RefutoVacuous}|{a.elfDivInstructions}|{a.landlockAbi}|{a.memfdSealedWriteEperm}|{ekStr}|{s.committedBeforeReveal}|{s.peekedBeforeCommit}|{s.answerCorrect}|{s.prereqsMastered}"
  mkRow id "pqc_attest_cases" exp payload

def baseCoopBundle : ConstellationCore.CoopPoolReciprocity.V400SuperConvergenceBundle :=
  ⟨256, 512, 0, true, ⟨0xA1B2, 0xA1B2, true, true, 120, 0, false⟩,
   4, 100, 20, 1000, 100, [30, 30, 40],
   70, 85, 3, 1, 2, 10, 0,
   ⟨52, 52, 0, 0, 0, 0, 0, 1, 10, 1, 1⟩,
   ⟨true, true, 0, 0, 0, false, 0⟩⟩

def baseCertOs : ConstellationCore.CertKernelMPC.OsCaseInput :=
  ⟨true, 15, 4096, 65536, 15, 5, 5, 2,
   [⟨1, 1, 15, true⟩, ⟨2, 1, 7, true⟩, ⟨3, 2, 5, true⟩],
   ⟨0, 4096⟩, ⟨0, 2048⟩, ⟨2048, 2048⟩⟩

def baseCertCrypto : ConstellationCore.CertKernelMPC.CryptoSpdzInput :=
  ⟨7, 11, 77, 13, 19, 1234567, 247,
   (1234567 * 247) % ConstellationCore.CertKernelMPC.M61,
   true, true, true, 9001, 9001⟩

def baseCertDecent : ConstellationCore.CertKernelMPC.DecentEconInput :=
  ⟨100, 120, 80, 20, 500, 50, 1, 4⟩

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
  mkMlsRow "mls-12-reject-split-commit" ⟨7, 8, 4, 3, true, true, true, false⟩,

  -- 12 OS eBPF ALU32 vectors (bounds refinement, wraparound, CVE sign-extension confusion)
  mkEbpfRow "ebpf-01-accept-basic" ⟨0, 31, 0, 31⟩ 8 64,
  mkEbpfRow "ebpf-02-accept-exact-edge" ⟨0, 63, 0, 63⟩ 0 64,
  mkEbpfRow "ebpf-03-accept-zero-range" ⟨0, 0, 0, 0⟩ 0 1,
  mkEbpfRow "ebpf-04-accept-refined-s32" ⟨16, 127, 0, 255⟩ 128 256,
  mkEbpfRow "ebpf-05-accept-max-s32-safe" ⟨0, 2147483647, 0, 2147483647⟩ 0 2147483648,
  mkEbpfRow "ebpf-06-reject-h4-sign-confusion" ⟨4294967295, 4294967295, -1, -1⟩ 0 64,
  mkEbpfRow "ebpf-07-reject-sign-bit-min" ⟨2147483648, 2147483648, -2147483648, -2147483648⟩ 0 64,
  mkEbpfRow "ebpf-08-reject-straddle-sign" ⟨0, 2147483648, -2147483648, 2147483647⟩ 0 64,
  mkEbpfRow "ebpf-09-reject-alu32-wrap" ⟨0, 2147483647, 0, 2147483647⟩ 2147483649 4294967296,
  mkEbpfRow "ebpf-10-reject-buf-exact-oob" ⟨0, 32, 0, 32⟩ 32 64,
  mkEbpfRow "ebpf-11-reject-u32-inverted" ⟨40, 20, 20, 40⟩ 0 64,
  mkEbpfRow "ebpf-12-reject-s32-neg-floor" ⟨0, 15, -1, 15⟩ 0 64,

  -- 12 Decentralized BFT 3f+1 Quorum vectors (pigeonhole overlap, exact 2f split-brain, boundaries)
  mkBftRow "bft-01-accept-f1-n4-q3-q3" 4 1 3 3,
  mkBftRow "bft-02-accept-f2-n7-q5-q5" 7 2 5 5,
  mkBftRow "bft-03-accept-f3-n10-q7-q7" 10 3 7 7,
  mkBftRow "bft-04-accept-f0-n1-q1-q1" 1 0 1 1,
  mkBftRow "bft-05-accept-asym-n4-q4-q2" 4 1 4 2,
  mkBftRow "bft-06-accept-large-n16-f5" 16 5 11 11,
  mkBftRow "bft-07-reject-h5-subquorum-2f" 4 1 2 2,
  mkBftRow "bft-08-reject-boundary-sum-eq-nf" 4 1 3 2,
  mkBftRow "bft-09-reject-n-lt-3f1" 3 1 3 3,
  mkBftRow "bft-10-reject-f2-subquorum-4" 7 2 4 4,
  mkBftRow "bft-11-reject-q1-gt-n" 4 1 5 3,
  mkBftRow "bft-12-reject-f2-boundary-eq" 7 2 5 4,

  -- 12 OS Confidential Realm + WASI vectors (Lab 7: accept, attenuation, H6 debug/alias/amp rejects)
  mkRealmRow "realm-01-accept-attenuated" ⟨true, true, true, 0, 255, 15, 15, 0⟩,
  mkRealmRow "realm-02-accept-16bit-mask" ⟨true, true, true, 0, 65535, 3855, 3855, 0⟩,
  mkRealmRow "realm-03-accept-zero-req" ⟨true, true, true, 0, 4095, 0, 0, 0⟩,
  mkRealmRow "realm-04-accept-disjoint-zero" ⟨true, true, true, 0, 170, 85, 0, 0⟩,
  mkRealmRow "realm-05-accept-twohop-cap" ⟨true, true, true, 0, 255, 60, 60, 0⟩,
  mkRealmRow "realm-06-reject-h6-debug-enabled" ⟨true, true, false, 0, 255, 15, 15, 0⟩,
  mkRealmRow "realm-07-reject-host-alias" ⟨true, true, true, 1, 255, 15, 15, 0⟩,
  mkRealmRow "realm-08-reject-rim-mismatch" ⟨false, true, true, 0, 255, 15, 15, 0⟩,
  mkRealmRow "realm-09-reject-rem-invalid" ⟨true, false, true, 0, 255, 15, 15, 0⟩,
  mkRealmRow "realm-10-reject-wasi-amplify" ⟨true, true, true, 0, 15, 3, 15, 0⟩,
  mkRealmRow "realm-11-reject-wasi-undergrant" ⟨true, true, true, 0, 255, 15, 7, 0⟩,
  mkRealmRow "realm-12-reject-ambient-fd" ⟨true, true, true, 0, 255, 15, 15, 2⟩,

  -- 12 Crypto x Decentralized C2SP Witness Quorum + EIP-7594 PeerDAS vectors (Lab 8)
  mkC2spRow "c2sp-01-accept-n4-f1-t3" ⟨4, 1, 3, 3, 0, 1, 100, 120, true, 64, 16, 16, 16⟩,
  mkC2spRow "c2sp-02-accept-n7-f2-t5" ⟨7, 2, 5, 6, 0, 1, 50, 75, true, 64, 32, 20, 16⟩,
  mkC2spRow "c2sp-03-accept-n10-f3-t7" ⟨10, 3, 7, 10, 0, 1, 0, 0, true, 128, 128, 32, 16⟩,
  mkC2spRow "c2sp-04-accept-exact-min-das" ⟨4, 1, 3, 4, 0, 1, 10, 10, true, 1, 0, 16, 16⟩,
  mkC2spRow "c2sp-05-accept-higher-min-s" ⟨7, 2, 5, 5, 0, 1, 200, 250, true, 64, 64, 24, 20⟩,
  mkC2spRow "c2sp-06-reject-h7-underquorum" ⟨4, 1, 2, 2, 0, 1, 100, 120, true, 64, 16, 16, 16⟩,
  mkC2spRow "c2sp-07-reject-domain-collision" ⟨7, 2, 5, 5, 0, 0, 10, 12, true, 64, 16, 16, 16⟩,
  mkC2spRow "c2sp-08-reject-leaf-prefix-bad" ⟨7, 2, 5, 5, 2, 1, 10, 12, true, 64, 16, 16, 16⟩,
  mkC2spRow "c2sp-09-reject-tree-rollback" ⟨7, 2, 5, 5, 0, 1, 120, 119, true, 64, 16, 16, 16⟩,
  mkC2spRow "c2sp-10-reject-consistency-bad" ⟨7, 2, 5, 5, 0, 1, 100, 120, false, 64, 16, 16, 16⟩,
  mkC2spRow "c2sp-11-reject-peerdas-undersamp" ⟨7, 2, 5, 5, 0, 1, 100, 120, true, 64, 16, 8, 16⟩,
  mkC2spRow "c2sp-12-reject-withheld-gt-cols" ⟨7, 2, 5, 5, 0, 1, 100, 120, true, 64, 65, 16, 16⟩,

  -- 12 Learning x Teaching Anytime-Valid e-Process RLVR + Q-Matrix ZPD vectors (Lab 9)
  mkRlvrZpdRow "rlvrzpd-01-accept-exact-edge"
    ⟨true, true, true, 1000000, 20, 4000000, 5000000⟩ ⟨true, 7, 15, 500, 500, 50, true, true⟩,
  mkRlvrZpdRow "rlvrzpd-02-accept-strong-wealth"
    ⟨true, true, true, 1000000, 25, 10000000, 4000000⟩ ⟨true, 3, 7, 450, 480, 50, true, true⟩,
  mkRlvrZpdRow "rlvrzpd-03-accept-zpd-low-edge"
    ⟨true, true, true, 1000, 20, 5000, 5000⟩ ⟨true, 15, 15, 450, 500, 50, true, true⟩,
  mkRlvrZpdRow "rlvrzpd-04-accept-zpd-high-edge"
    ⟨true, true, true, 1000, 20, 5000, 5000⟩ ⟨true, 0, 0, 550, 500, 50, true, true⟩,
  mkRlvrZpdRow "rlvrzpd-05-accept-superset-mask"
    ⟨true, true, true, 100, 20, 2000, 200⟩ ⟨true, 5, 255, 600, 620, 30, true, true⟩,
  mkRlvrZpdRow "rlvrzpd-06-reject-h8-unkilled-mut"
    ⟨true, false, true, 1000000, 20, 10000000, 5000000⟩ ⟨true, 7, 7, 500, 510, 50, true, true⟩,
  mkRlvrZpdRow "rlvrzpd-07-reject-unclean-k6"
    ⟨true, true, false, 1000000, 20, 10000000, 5000000⟩ ⟨true, 7, 7, 500, 510, 50, true, true⟩,
  mkRlvrZpdRow "rlvrzpd-08-reject-ville-null"
    ⟨true, true, true, 1000000, 20, 1000000, 1000000⟩ ⟨true, 7, 7, 500, 510, 50, true, true⟩,
  mkRlvrZpdRow "rlvrzpd-09-reject-low-invalpha"
    ⟨true, true, true, 1000000, 19, 10000000, 5000000⟩ ⟨true, 7, 7, 500, 510, 50, true, true⟩,
  mkRlvrZpdRow "rlvrzpd-10-reject-missing-prereq"
    ⟨true, true, true, 1000000, 20, 10000000, 5000000⟩ ⟨true, 7, 3, 500, 510, 50, true, true⟩,
  mkRlvrZpdRow "rlvrzpd-11-reject-out-of-zpd"
    ⟨true, true, true, 1000000, 20, 10000000, 5000000⟩ ⟨true, 7, 7, 500, 600, 50, true, true⟩,
  mkRlvrZpdRow "rlvrzpd-12-reject-answer-leak"
    ⟨true, true, true, 1000000, 20, 10000000, 5000000⟩ ⟨true, 7, 7, 500, 510, 50, true, false⟩,

  -- 12 All-6-Pillars VeriWorldControl vectors (Lab 10: 6 accept + 6 reject across OS/Crypto/Decent/Learning/Teaching/OSS)
  mkVwcRow "vwc-01-accept-canonical" canonicalBundle,
  mkVwcRow "vwc-02-accept-tight-os-cap"
    { canonicalBundle with allowMask := 5, reqMask := 5, os := { canonicalBundle.os with denials := 2, maxRetries := 3 } },
  mkVwcRow "vwc-03-accept-higher-epoch-kem"
    { canonicalBundle with crypto := { canonicalBundle.crypto with epoch := 41, chunksReceived := 8, chunksTotal := 8 }, msgEpoch := 42 },
  mkVwcRow "vwc-04-accept-f1-n4-tlog"
    { canonicalBundle with decent := { canonicalBundle.decent with pqcSigBytes := 2420, validatorCount := 4, maxByzantine := 1, witnessCount := 3 } },
  mkVwcRow "vwc-05-accept-tight-mdl-zpd"
    { canonicalBundle with
      learning := { canonicalBundle.learning with wakeFixes := 2, wakeRegressions := 1, anchorBefore := 10, anchorAfter := 10, mdlBefore := 100, penaltyBefore := 10, mdlAfter := 99, penaltyAfter := 10 },
      teaching := { canonicalBundle.teaching with errorMeasureBefore := 2, errorMeasureAfter := 1, stepsRemaining := 1, hintLevel := 1, fullProofLevel := 2 } },
  mkVwcRow "vwc-06-accept-exact-leaf-max"
    { canonicalBundle with decent := { canonicalBundle.decent with maxLeafBytes := 32, oldTreeSize := 1, newTreeSize := 1 }, oss := { canonicalBundle.oss with buildHashA := 1, buildHashB := 1 } },
  mkVwcRow "vwc-07-reject-os-dirty-caps"
    { canonicalBundle with os := { canonicalBundle.os with dirtyCaps := 1 } },
  mkVwcRow "vwc-08-reject-h9-incomplete-chunks"
    { canonicalBundle with crypto := { canonicalBundle.crypto with chunksReceived := 2, chunksTotal := 4 } },
  mkVwcRow "vwc-09-reject-decent-dup-witness"
    { canonicalBundle with decent := { canonicalBundle.decent with duplicateWitnesses := 1 } },
  mkVwcRow "vwc-10-reject-learning-anchor-drop"
    { canonicalBundle with learning := { canonicalBundle.learning with anchorAfter := 42 } },
  mkVwcRow "vwc-11-reject-teaching-proof-leak"
    { canonicalBundle with teaching := { canonicalBundle.teaching with answerLeaked := true } },
  mkVwcRow "vwc-12-reject-oss-nonzero-sorry"
    { canonicalBundle with oss := { canonicalBundle.oss with sorryCount := 1 } },

  -- 12 Decentralized Cooperative Proof-Pool vectors (Lab 11: 6 accept + 6 reject)
  mkCoopRow "coop-01-accept-canonical" baseCoopBundle,
  mkCoopRow "coop-02-accept-advisor-noise"
    { baseCoopBundle with
      rcpt := { baseCoopBundle.rcpt with advisorScore := 999, advisorHint := true },
      k7State := { baseCoopBundle.k7State with advisorVerdict := true, advisorConfidence := 100 } },
  mkCoopRow "coop-03-accept-breakeven-minus1"
    { baseCoopBundle with workers := 4, work := 100, overhead := 74 },
  mkCoopRow "coop-04-accept-two-workers"
    { baseCoopBundle with workers := 2, work := 50, overhead := 24, sybilWeights := [50, 50] },
  mkCoopRow "coop-05-accept-tight-mem-clt"
    { baseCoopBundle with memUsed := 512, memCap := 512, cltIntrinsic := 5, cltExtraneous := 2, cltGermane := 3, cltCap := 10 },
  mkCoopRow "coop-06-accept-zero-weights"
    { baseCoopBundle with sybilWeights := [] },
  mkCoopRow "coop-07-reject-exact-breakeven"
    { baseCoopBundle with workers := 4, work := 100, overhead := 75 },
  mkCoopRow "coop-08-reject-single-worker"
    { baseCoopBundle with workers := 1, work := 100, overhead := 0 },
  mkCoopRow "coop-09-reject-unverified-advisor-override"
    { baseCoopBundle with rcpt := { baseCoopBundle.rcpt with kernelVerified := false, advisorHint := true } },
  mkCoopRow "coop-10-reject-os-host-write"
    { baseCoopBundle with hostWrites := 1 },
  mkCoopRow "coop-11-reject-k6-smuggle"
    { baseCoopBundle with k6Inputs := { baseCoopBundle.k6Inputs with smuggledCount := 1 } },
  mkCoopRow "coop-12-reject-k7-phase1-breach"
    { baseCoopBundle with k7State := { baseCoopBundle.k7State with phase1PreImportPassed := false, advisorVerdict := true } },

  -- 12 CertKernelMPC OS x Crypto x Decentralized vectors (Lab 12: 6 accept + 6 reject)
  mkCertMpcRow "certmpc-01-accept-canonical" baseCertOs baseCertCrypto baseCertDecent,
  mkCertMpcRow "certmpc-02-accept-full-mask"
    { baseCertOs with mintMask := 15, claimedChildRights := 15 } baseCertCrypto baseCertDecent,
  mkCertMpcRow "certmpc-03-accept-zero-child"
    { baseCertOs with mintMask := 0, claimedChildRights := 0 } baseCertCrypto baseCertDecent,
  mkCertMpcRow "certmpc-04-accept-larger-spdz"
    baseCertOs
    ⟨101, 203, 20503, 307, 409, 9876543, 125563,
     (9876543 * 125563) % ConstellationCore.CertKernelMPC.M61, true, true, true, 42, 42⟩
    baseCertDecent,
  mkCertMpcRow "certmpc-05-accept-vcg-underbid"
    baseCertOs baseCertCrypto { baseCertDecent with altBid := 10 },
  mkCertMpcRow "certmpc-06-accept-tight-escrow"
    baseCertOs baseCertCrypto { baseCertDecent with bond := 201, bribe := 50, pNum := 1, pDen := 4 },
  mkCertMpcRow "certmpc-07-reject-h11-unsealed-memfd"
    { baseCertOs with sealMask := 7 } baseCertCrypto baseCertDecent,
  mkCertMpcRow "certmpc-08-reject-cdt-rights-amplify"
    { baseCertOs with claimedChildRights := 15 } baseCertCrypto baseCertDecent,
  mkCertMpcRow "certmpc-09-reject-frame-overlap"
    { baseCertOs with childFrameB := ⟨1024, 2048⟩ } baseCertCrypto baseCertDecent,
  mkCertMpcRow "certmpc-10-reject-forged-spdz-mac"
    baseCertOs
    { baseCertCrypto with openedMac := (baseCertCrypto.openedMac + 1) % ConstellationCore.CertKernelMPC.M61 }
    baseCertDecent,
  mkCertMpcRow "certmpc-11-reject-hybrid-pq-false"
    baseCertOs { baseCertCrypto with pqValid := false } baseCertDecent,
  mkCertMpcRow "certmpc-12-reject-underfunded-escrow"
    baseCertOs baseCertCrypto { baseCertDecent with bond := 100, bribe := 50, pNum := 1, pDen := 4 },

  -- 18 Real-Code CVE Pedagogy vectors (Lab 13 Pillar 52: 8 session + 10 5-pillar checks)
  mkCveSessRow "cve-01-accept-canonical"
    ConstellationCore.RealCodeCvePedagogy.canonicalLab10Attempt
    ConstellationCore.RealCodeCvePedagogy.canonicalLab10Schedule,
  mkCveSessRow "cve-02-accept-tight-clt"
    { ConstellationCore.RealCodeCvePedagogy.canonicalLab10Attempt with
      commitReveal := { ConstellationCore.RealCodeCvePedagogy.canonicalLab10CommitReveal with cltLoad := 7, cltBudget := 7 } }
    ConstellationCore.RealCodeCvePedagogy.canonicalLab10Schedule,
  mkCveSessRow "cve-03-accept-zpd-edges"
    ConstellationCore.RealCodeCvePedagogy.canonicalLab10Attempt
    { ConstellationCore.RealCodeCvePedagogy.canonicalLab10Schedule with pLoBps := 5000, pHatBps := 6500, pHiBps := 8500 },
  mkCveSessRow "cve-04-accept-higher-caln"
    ConstellationCore.RealCodeCvePedagogy.canonicalLab10Attempt
    { ConstellationCore.RealCodeCvePedagogy.canonicalLab10Schedule with calN := 99, alphaNum := 1, alphaDen := 20 },
  mkCveSessRow "cve-05-reject-h12-precommit-peek"
    { ConstellationCore.RealCodeCvePedagogy.canonicalLab10Attempt with
      commitReveal := { ConstellationCore.RealCodeCvePedagogy.canonicalLab10CommitReveal with preCommitHintPeeks := 1 } }
    ConstellationCore.RealCodeCvePedagogy.canonicalLab10Schedule,
  mkCveSessRow "cve-06-reject-nonzero-sorry"
    { ConstellationCore.RealCodeCvePedagogy.canonicalLab10Attempt with sorryCount := 1 }
    ConstellationCore.RealCodeCvePedagogy.canonicalLab10Schedule,
  mkCveSessRow "cve-07-reject-missing-prereq"
    ConstellationCore.RealCodeCvePedagogy.canonicalLab10Attempt
    { ConstellationCore.RealCodeCvePedagogy.canonicalLab10Schedule with masteredMask := 3 },
  mkCveSessRow "cve-08-reject-unkilled-mutant"
    { ConstellationCore.RealCodeCvePedagogy.canonicalLab10Attempt with
      commitReveal := { ConstellationCore.RealCodeCvePedagogy.canonicalLab10CommitReveal with mutantKilled := false } }
    ConstellationCore.RealCodeCvePedagogy.canonicalLab10Schedule,
  mkCveIoUringRow "cve-09-accept-iouring" 64 2 5 32 1,
  mkCveIoUringRow "cve-10-reject-iouring-badtag" 64 2 5 32 0,
  mkCveOpenMlsRow "cve-11-accept-openmls" true true 0 7 8,
  mkCveOpenMlsRow "cve-12-reject-openmls-zombie" true true 1 7 8,
  mkCveCometBftRow "cve-13-accept-cometbft" 7 2 5 5 0 1,
  mkCveCometBftRow "cve-14-reject-cometbft-merkle" 7 2 5 5 0 0,
  mkCveFsrsRow "cve-15-accept-fsrs" 3 7 8800 7900 1400 100 36500,
  mkCveFsrsRow "cve-16-reject-fsrs-nonmono" 3 7 7900 8800 1400 100 36500,
  mkCveTufRow "cve-17-accept-tuf" 11 12 2000 1500 true,
  mkCveTufRow "cve-18-reject-tuf-rollback" 12 11 2000 1500 true,

  -- 8 Pillar-53 4-Way Parity Cases (`pcek_v1_cases`: Lean 4.37.0 x Rust x WASM x WSL2 C11 ASan+UBSan)
  mkPcekV1OsRow "pcek-os-01-accept-canonical" ⟨15, 7, 5, 5, true, true, true, true⟩,
  mkPcekV1OsRow "pcek-os-02-accept-exact-attenuated" ⟨15, 255, 85, 17, true, true, true, true⟩,
  mkPcekV1OsRow "pcek-os-03-reject-unsealed-memfd" ⟨7, 7, 5, 5, true, true, true, true⟩,
  mkPcekV1OsRow "pcek-os-04-reject-cap-escalation" ⟨15, 7, 5, 7, true, true, true, true⟩,
  mkPcekV1OsRow "pcek-os-05-reject-no-seccomp" ⟨15, 7, 5, 5, true, false, true, true⟩,
  mkPcekV1OsRow "pcek-os-06-reject-sealed-write-allowed" ⟨15, 7, 5, 5, true, true, true, false⟩,
  mkPcekV1ShaAbcRow,
  mkPcekV1DomShaAbcRow,

  -- 16 Pillar-53 Full 6-Pillar Bundle Parity Scenarios (`pcek_bundle`: Lean x Python x Rust x WASM)
  mkPcekBundleRow "pcek-00-accept-canonical"
    ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle,
  mkPcekBundleRow "pcek-01-reject-os-unsealed"
    { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle with
      os := { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.os with seals := 7 } },
  mkPcekBundleRow "pcek-02-reject-os-cap-escalate"
    { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle with
      os := { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.os with requestedCapMask := 8 } },
  mkPcekBundleRow "pcek-03-reject-os-no-seccomp"
    { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle with
      os := { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.os with seccompEnabled := false } },
  mkPcekBundleRow "pcek-04-reject-crypto-malleable-s"
    { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle with
      crypto := { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.crypto with sCanonical := false } },
  mkPcekBundleRow "pcek-05-reject-crypto-torsion-key"
    { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle with
      crypto := { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.crypto with cofactorClear := false } },
  mkPcekBundleRow "pcek-06-reject-tlog-underquorum"
    { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle with
      tlog := { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.tlog with signedDistinctWitnesses := 2 } },
  mkPcekBundleRow "pcek-07-reject-tlog-dup-witness"
    { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle with
      tlog := { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.tlog with duplicateWitnessCount := 1 } },
  mkPcekBundleRow "pcek-08-reject-tlog-rollback"
    { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle with
      tlog := { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.tlog with oldTreeSize := 17 } },
  mkPcekBundleRow "pcek-09-reject-tlog-domain-collision"
    { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle with
      tlog := { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.tlog with merkleInnerTag := 0 } },
  mkPcekBundleRow "pcek-10-reject-learning-missing-prereq"
    { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle with
      learning := { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.learning with masteredMask := 3 } },
  mkPcekBundleRow "pcek-11-reject-learning-lapse"
    { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle with
      learning := { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.learning with recalled := false } },
  mkPcekBundleRow "pcek-12-reject-teaching-no-ce"
    { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle with
      teaching := { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.teaching with counterexampleTriggered := false } },
  mkPcekBundleRow "pcek-13-reject-teaching-proof-leaked"
    { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle with
      teaching := { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.teaching with solutionLeaked := true } },
  mkPcekBundleRow "pcek-14-reject-oss-k6-smuggle"
    { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle with
      oss := { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.oss with k6SmuggledCount := 1 } },
  mkPcekBundleRow "pcek-15-reject-oss-tcb-bloat"
    { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle with
      oss := { ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.oss with dualTcbBps := 501 } },

  -- 4 Pillar-53 8-Opcode Fuel-Bounded Bytecode VM Vectors (`pcek_vm_cases`: 4-way Lean x Rust x WASM x C11)
  mkPcekVmRow "pcek-vm-01-accept-prog1-42" "prog1"
    ConstellationCore.ProofCarryingExecKernel.pcekCanonicalProg1 32 42 10,
  mkPcekVmRow "pcek-vm-02-accept-prog2-184" "prog2"
    ConstellationCore.ProofCarryingExecKernel.pcekCanonicalProg2 32 184 8,
  mkPcekVmRow "pcek-vm-03-reject-zero-fuel" "prog1"
    ConstellationCore.ProofCarryingExecKernel.pcekCanonicalProg1 0 42 10,
  mkPcekVmRow "pcek-vm-04-reject-low-fuel-prog2" "prog2"
    ConstellationCore.ProofCarryingExecKernel.pcekCanonicalProg2 3 184 8,

  -- 6 Pillar-53 RFC 6962 Merkle & RFC 8032 Ed25519 Curve/Malleability Vectors (`pcek_merkle_ed25519`)
  (let leaf0 := [97, 98, 99]
   let leaf1 := [100, 101, 102]
   let root := ConstellationCore.ProofCarryingExecKernel.merkleNodeHash
     (ConstellationCore.ProofCarryingExecKernel.merkleLeafHash leaf0)
     (ConstellationCore.ProofCarryingExecKernel.merkleLeafHash leaf1)
   let exp := ConstellationCore.ProofCarryingExecKernel.verifyMerkleInclusion
     leaf0 [(false, ConstellationCore.ProofCarryingExecKernel.merkleLeafHash leaf1)] root
   mkRow "pcek-merkle-01-accept-leaf0" "pcek_merkle_ed25519" exp (jStr "pcek_merkle|abc|def|0|abc")),
  (let leaf0 := [97, 98, 99]
   let leaf1 := [100, 101, 102]
   let root := ConstellationCore.ProofCarryingExecKernel.merkleNodeHash
     (ConstellationCore.ProofCarryingExecKernel.merkleLeafHash leaf0)
     (ConstellationCore.ProofCarryingExecKernel.merkleLeafHash leaf1)
   let exp := ConstellationCore.ProofCarryingExecKernel.verifyMerkleInclusion
     leaf1 [(true, ConstellationCore.ProofCarryingExecKernel.merkleLeafHash leaf0)] root
   mkRow "pcek-merkle-02-accept-leaf1" "pcek_merkle_ed25519" exp (jStr "pcek_merkle|abc|def|1|def")),
  (let leaf0 := [97, 98, 99]
   let leaf1 := [100, 101, 102]
   let root := ConstellationCore.ProofCarryingExecKernel.merkleNodeHash
     (ConstellationCore.ProofCarryingExecKernel.merkleLeafHash leaf0)
     (ConstellationCore.ProofCarryingExecKernel.merkleLeafHash leaf1)
   let exp := ConstellationCore.ProofCarryingExecKernel.verifyMerkleInclusion
     [97, 98, 100] [(false, ConstellationCore.ProofCarryingExecKernel.merkleLeafHash leaf1)] root
   mkRow "pcek-merkle-03-reject-tamper" "pcek_merkle_ed25519" exp (jStr "pcek_merkle|abc|def|0|abd")),
  (let exp :=
     ConstellationCore.ProofCarryingExecKernel.onEd25519Curve
       ConstellationCore.ProofCarryingExecKernel.ED25519_BX
       ConstellationCore.ProofCarryingExecKernel.ED25519_BY &&
     ConstellationCore.ProofCarryingExecKernel.ed25519StrictAdmit
       ConstellationCore.ProofCarryingExecKernel.ED25519_BY 42
   mkRow "pcek-ed25519-01-accept-basepoint" "pcek_merkle_ed25519" exp (jStr "pcek_ed25519|basepoint|42")),
  (let exp :=
     ConstellationCore.ProofCarryingExecKernel.ed25519StrictAdmit
       ConstellationCore.ProofCarryingExecKernel.ED25519_BY
       ConstellationCore.ProofCarryingExecKernel.ED25519_L
   mkRow "pcek-ed25519-02-reject-malleable-s" "pcek_merkle_ed25519" exp (jStr "pcek_ed25519|malleable_s|L")),
  (let exp := ConstellationCore.ProofCarryingExecKernel.onEd25519Curve 1 2
   mkRow "pcek-ed25519-03-reject-offcurve" "pcek_merkle_ed25519" exp (jStr "pcek_ed25519|offcurve|1|2")),

  -- 6 Pillar-53 OS Triple-Jail + Palomar 8/8 + Master VM Admission Vectors (`pcek_triplejail_palomar8`)
  mkPcekTripleJailRow "pcek-tj-01-accept-canonical"
    ⟨ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.os, true, true⟩,
  mkPcekTripleJailRow "pcek-tj-02-reject-no-landlock"
    ⟨ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.os, false, true⟩,
  mkPcekTripleJailRow "pcek-tj-03-reject-rw-mmap"
    ⟨ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.os, true, false⟩,
  mkPcekPalomar8Row "pcek-p8-01-accept-canonical"
    ⟨ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.oss, 0⟩,
  mkPcekPalomar8Row "pcek-p8-02-reject-k8-vacuity"
    ⟨ConstellationCore.ProofCarryingExecKernel.canonicalPcekBundle.oss, 1⟩,
  mkRow "pcek-master-01-reject-vm-zero-fuel" "pcek_triplejail_palomar8"
    (ConstellationCore.ProofCarryingExecKernel.pcekMasterAdmit
      { ConstellationCore.ProofCarryingExecKernel.canonicalPcekMaster with vmFuel := 0 })
    (jStr "pcek_master_vm|prog1|0|42"),

  -- 8 Pillar-54 NIST FIPS 203 ML-KEM + Proof-Carrying Attestation Vectors (Lab 15 `pqc_attest_cases`)
  mkPqcAttestRow "pqc-01-accept-canonical"
    ConstellationCore.ProofCarryingPqcAttest.canonicalPqcMasterBundle,
  mkPqcAttestRow "pqc-02-accept-f2-n7-q5"
    { ConstellationCore.ProofCarryingPqcAttest.canonicalPqcMasterBundle with
      attest := { ConstellationCore.ProofCarryingPqcAttest.canonicalPqcAttestState with
        maxByzantine := 2, totalWitnesses := 7, validDistinctSigners := 5 } },
  mkRow "pqc-03-accept-d10-barrett-2079" "pqc_attest_cases"
    (decide (ConstellationCore.ProofCarryingPqcAttest.pqcCompressBarrettCT .d10 2079 = 640) &&
     decide (ConstellationCore.ProofCarryingPqcAttest.pqcCompressExact .d10 2079 = 640))
    (jStr "pqc_barrett_d10|2079|1665|640"),
  mkRow "pqc-04-reject-d10-mutant-2079" "pqc_attest_cases"
    (decide ((((2079 * 2 ^ 10 + 1664) * 1290167) / (2 ^ 32)) % (2 ^ 10) = 640))
    (jStr "pqc_barrett_d10|2079|1664|640"),
  mkPqcAttestRow "pqc-05-reject-h14-kyberslash-div"
    { ConstellationCore.ProofCarryingPqcAttest.canonicalPqcMasterBundle with
      attest := { ConstellationCore.ProofCarryingPqcAttest.canonicalPqcAttestState with
        elfDivInstructions := 1 } },
  mkPqcAttestRow "pqc-06-reject-noncanon-ek-3329"
    { ConstellationCore.ProofCarryingPqcAttest.canonicalPqcMasterBundle with
      ekCoeffs := [0, 3329] },
  mkPqcAttestRow "pqc-07-reject-bft-underquorum"
    { ConstellationCore.ProofCarryingPqcAttest.canonicalPqcMasterBundle with
      attest := { ConstellationCore.ProofCarryingPqcAttest.canonicalPqcAttestState with
        validDistinctSigners := 2 } },
  mkPqcAttestRow "pqc-08-reject-socratic-peek"
    { ConstellationCore.ProofCarryingPqcAttest.canonicalPqcMasterBundle with
      socratic := { ConstellationCore.ProofCarryingPqcAttest.canonicalPqcMasterBundle.socratic with
        peekedBeforeCommit := true } }
]

def main : IO Unit := do
  let json := renderGoldenVectorsJson allGoldenVectors ++ "\n"
  IO.FS.writeFile "../artifacts/golden_vectors.json" json
  IO.println s!"emitted_vectors={allGoldenVectors.length}"
