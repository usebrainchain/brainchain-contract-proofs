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
# DecisionLog of BrainChain contract set 3.7.0

The statements of the DecisionLog kit, about the deployed runtime at `0xe6AF592Bd28eF095E5bA16af09EFA03f7c5deE05` on BrainChain testnet
(chain 274630), certified as `Blanc.Lift.BrainChain.Log.code` by the model this kit pins. Each statement is
pinned in `set-3.7.0/lean/Claims.lean` of usebrainchain/brainchain-contract-proofs and proved there;
`record_requires_fresh_attestation` is the reference. A task names one theorem of this file.
-/

namespace BrainChainKit.Log

open Jaune Blanc Blanc.Lift Blanc.Lift.WriteSite Blanc.Lift.BrainChain Blanc.Lift.BrainChain.Log

theorem record_requires_fresh_attestation {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = recordSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :
    attestationIn F.sevm F.devm = 0 ∨
      F.sevm.benvStat.time.toNat ≤
        attestedAtIn F.sevm F.devm + maxAttestationAgeIn F.sevm F.devm := sorry

theorem setMaxAttestationAge_requires_owner_in_bounds {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = setMaxAttestationAgeSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :
    F.sevm.caller = ownerIn F.sevm F.devm ∧
      minAttestationAge ≤ (Sevm.argWord F.sevm 0).toNat ∧
      (Sevm.argWord F.sevm 0).toNat ≤ maxAttestationAgeBound := sorry

theorem freshWord_writes {root node : Exec.Deriv} (pc : root.pc = 0)
    (onCode : root.sevm.code = code) (fork : CoveredFork root.sevm.benvStat.fork)
    (chain : Exec.Deriv.ParentPrefix root node)
    {write : Exec.StorageWrite} (found : Exec.Deriv.successfulSstore? node = some write)
    (slot : write.key = 12) :
    Sevm.selector root.sevm = setMaxAttestationAgeSelector ∨
      Sevm.selector root.sevm = setBrainSelector ∨
      Sevm.selector root.sevm = attestBrainSelector ∨ Sevm.selector root.sevm = recordSelector ∨
      HashSlot root.sevm 12 := sorry

end BrainChainKit.Log
