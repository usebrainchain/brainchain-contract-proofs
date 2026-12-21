import Blanc.Lift.BrainChain.V370.Gate.Writes
import Blanc.Lift.BrainChain.V370.Board.Writes
import Blanc.Lift.BrainChain.V370.Executor.Marks
import Blanc.Lift.BrainChain.V370.Board.Transfer
import Blanc.Lift.BrainChain.V370.Board.Finalize
import Blanc.Lift.BrainChain.V370.Board.PaySettle
import Blanc.Lift.BrainChain.V370.Board.FinalizePay
import Blanc.Lift.BrainChain.V370.Board.FinalizeRuled
import Blanc.Lift.BrainChain.V370.Board.FinalizeAppealed
import Blanc.Lift.BrainChain.V370.Board.FinalizeAll
import Blanc.Lift.BrainChain.V370.Board.Ruling
import Blanc.Lift.BrainChain.V370.Board.RuleWalk
import Blanc.Lift.BrainChain.V370.Board.RulePays
import Blanc.Lift.BrainChain.V370.Board.AppealWalk
import Blanc.Lift.BrainChain.V370.Board.AppealPays
import Blanc.Lift.BrainChain.V370.Board.RulePaysLog
import Blanc.Lift.BrainChain.V370.Board.AppealLog
import Blanc.Lift.BrainChain.Log.Writes
import Blanc.Lift.BrainChain.V370.Board.Admin
import Blanc.Lift.BrainChain.V370.Board.VerdictGrade
import Blanc.Lift.BrainChain.V370.Staking.Guards
import Blanc.Lift.BrainChain.V370.Staking.Writes

/-!
# DecisionExecutor of BrainChain contract set 3.7.0

The statements of the DecisionExecutor kit, about the deployed runtime at `0xfb8EEb3659083c65F465bc0b374135Fe84f39CB0` on BrainChain testnet
(chain 274630), certified as `Blanc.Lift.BrainChain.V370.Executor.code` by the model this kit pins. Each statement is
pinned in `set-3.7.0/lean/Claims.lean` of usebrainchain/brainchain-contract-proofs and proved there;
`clearVeto_requires_admin` is the reference. A task names one theorem of this file.
-/

namespace BrainChainKit.Executor

open Jaune Blanc Blanc.Lift Blanc.Lift.WriteSite Blanc.Lift.BrainChain Blanc.Lift.BrainChain.V370.Executor

theorem clearVeto_requires_admin {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = clearVetoSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :
    ∃ out : Bytes, StaticAnswered F.sevm F.devm decisions ownerData out ∧ 32 ≤ out.length ∧
      Bytes.toB256 (out.take 32) = F.sevm.caller.toB256 := sorry

theorem veto_requires_guardian {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = vetoSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :
    F.sevm.caller = guardianIn F.sevm F.devm := sorry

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

theorem execute_marks_before_calls {R N : Exec.Deriv}
    (pc : R.pc = 0) (onCode : R.sevm.code = code)
    (stack : R.devm.stack = []) (memory : R.devm.memory = Mem.empty)
    (selector : Sevm.selector R.sevm = executeSelector)
    (fork : CoveredFork R.sevm.benvStat.fork)
    (apart : changeSlot (Sevm.argWord R.sevm 0) + 2 ≠ 0)
    (chain : Exec.Deriv.ParentPrefix R N) {x : Xinst}
    (external : Ninst.At N.sevm.code N.pc (.exec x)) :
    (x = .staticcall ∨ x = .call) ∧
      N.devm.getStorVal R.sevm.currentTarget (changeSlot (Sevm.argWord R.sevm 0) + 2) =
        markExecuted (flagsWord R.sevm R.devm (Sevm.argWord R.sevm 0)) := sorry

end BrainChainKit.Executor
