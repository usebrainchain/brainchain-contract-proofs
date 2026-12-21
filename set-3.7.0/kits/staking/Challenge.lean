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
# WorkerStaking of BrainChain contract set 3.7.0

The statements of the WorkerStaking kit, about the deployed runtime at `0xb770D0dCAF48E463e37aa04651E82b9a442EA7F1` on BrainChain testnet
(chain 274630), certified as `Blanc.Lift.BrainChain.V370.Staking.code` by the model this kit pins. Each statement is
pinned in `set-3.7.0/lean/Claims.lean` of usebrainchain/brainchain-contract-proofs and proved there;
`setSlasher_requires_owner` is the reference. A task names one theorem of this file.
-/

namespace BrainChainKit.Staking

open Jaune Blanc Blanc.Lift Blanc.Lift.WriteSite Blanc.Lift.BrainChain Blanc.Lift.BrainChain.V370.Staking

theorem setSlasher_requires_owner {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = setSlasherSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :
    F.sevm.caller = ownerIn F.sevm F.devm := sorry

theorem setOwner_requires_owner {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = setOwnerSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :
    F.sevm.caller = ownerIn F.sevm F.devm := sorry

theorem hold_requires_slasher {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = holdSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :
    slasherFlag F.sevm F.devm F.sevm.caller ≠ 0 := sorry

theorem release_requires_slasher {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = releaseSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :
    slasherFlag F.sevm F.devm F.sevm.caller ≠ 0 := sorry

theorem slash_requires_slasher {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = slashSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork)
    (apart : slasherSlot F.sevm.caller ≠ 0) :
    slasherFlag F.sevm F.devm F.sevm.caller ≠ 0 := sorry

theorem slashers_writes {root node : Exec.Deriv} (pc : root.pc = 0)
    (onCode : root.sevm.code = code) (fork : CoveredFork root.sevm.benvStat.fork)
    (chain : Exec.Deriv.ParentPrefix root node)
    {write : Exec.StorageWrite} (found : Exec.Deriv.successfulSstore? node = some write)
    {a : Adr} (slot : write.key = slasherSlot a) :
    Sevm.selector root.sevm = setSlasherSelector ∨ OtherSlot (slasherSlot a) := sorry

theorem frame_writes {root node : Exec.Deriv} (pc : root.pc = 0)
    (onCode : root.sevm.code = code) (fork : CoveredFork root.sevm.benvStat.fork)
    (chain : Exec.Deriv.ParentPrefix root node)
    {write : Exec.StorageWrite} (found : Exec.Deriv.successfulSstore? node = some write)
    (selected : Sevm.selector root.sevm = holdSelector ∨
      Sevm.selector root.sevm = releaseSelector ∨ Sevm.selector root.sevm = slashSelector) :
    OtherSlot write.key := sorry

end BrainChainKit.Staking
