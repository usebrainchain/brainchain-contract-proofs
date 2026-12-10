import Blanc.Lift.BrainChain.V370.Executor.Marks

/-!
# DecisionExecutor: who can veto, clear a veto and replace the guardian, and when a change runs

The statements of the DecisionExecutor kit, about the deployed runtime of BrainChain's decision
executor `0xa8422146BB0A66669f43e19460b793A1D375Ad8e` of contract set 3.7.0 on BrainChain testnet (chain 274630),
certified as `Blanc.Lift.BrainChain.V370.Executor.code` by the model this kit pins. A task names one
theorem of this file.

The premises are those of the GuardianGate kit. The guardian is the low 20 bytes of slot 3 of the
storage the frame starts with. The admin conclusions say that a static call to the DecisionLog
`0x38143da17afae4c994427744315348c904913b86` asking `owner()`, over the frame's starting state,
succeeds with at least 32 bytes whose first word is the caller's address; nothing is assumed about
the DecisionLog's code. A change's record sits at `keccak256(id ‖ 7)`, and its third word packs
`eta` (low 8 bytes), `executed` (byte 8) and `vetoed` (byte 9).
`execute_marks_before_call` is about every external instruction a frame running `execute(id)`
executes (`N` on the frame's own chain, at an instruction `.exec x`), whether or not the frame
later succeeds.

All five are proved in usebrainchain/brainchain-contract-proofs; `veto_requires_guardian` is the
reference.
-/

namespace BrainChainKit.Executor

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.V370.Executor

theorem veto_requires_guardian {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = vetoSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :
    F.sevm.caller = guardianIn F.sevm F.devm := sorry

theorem clearVeto_requires_admin {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = clearVetoSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :
    ∃ out : Bytes, StaticAnswered F.sevm F.devm decisions ownerData out ∧ 32 ≤ out.length ∧
      Bytes.toB256 (out.take 32) = F.sevm.caller.toB256 := sorry

theorem setGuardian_requires_admin {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = setGuardianSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :
    ∃ out : Bytes, StaticAnswered F.sevm F.devm decisions ownerData out ∧ 32 ≤ out.length ∧
      Bytes.toB256 (out.take 32) = F.sevm.caller.toB256 := sorry

theorem execute_requires_open_change {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = executeSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork)
    (apart : changeSlot (Sevm.argWord F.sevm 0) + 2 ≠ 0) :
    executedOf (flagsWord F.sevm F.devm (Sevm.argWord F.sevm 0)) = 0 ∧
      vetoedOf (flagsWord F.sevm F.devm (Sevm.argWord F.sevm 0)) = 0 ∧
      (etaOf (flagsWord F.sevm F.devm (Sevm.argWord F.sevm 0))).toNat ≤
        F.sevm.benvStat.time.toNat ∧
      F.sevm.benvStat.time.toNat ≤
        (etaOf (flagsWord F.sevm F.devm (Sevm.argWord F.sevm 0))).toNat + 1209600 := sorry

theorem execute_marks_before_call {R N : Exec.Deriv}
    (pc : R.pc = 0) (onCode : R.sevm.code = code)
    (stack : R.devm.stack = []) (memory : R.devm.memory = Mem.empty)
    (selector : Sevm.selector R.sevm = executeSelector)
    (fork : CoveredFork R.sevm.benvStat.fork)
    (apart : changeSlot (Sevm.argWord R.sevm 0) + 2 ≠ 0)
    (chain : Exec.Deriv.ParentPrefix R N) {x : Xinst}
    (external : Ninst.At N.sevm.code N.pc (.exec x)) :
    x = .call ∧
      N.devm.getStorVal R.sevm.currentTarget (changeSlot (Sevm.argWord R.sevm 0) + 2) =
        markExecuted (flagsWord R.sevm R.devm (Sevm.argWord R.sevm 0)) := sorry

end BrainChainKit.Executor
