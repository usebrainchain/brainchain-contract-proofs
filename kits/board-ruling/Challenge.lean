import Blanc.Lift.BrainChain.Board.RulePays
import Blanc.Lift.BrainChain.Board.AppealPays

/-!
# TaskBoard: a ruling pays only as its flag allows

The statements of the TaskBoard ruling kit, about the deployed runtime of BrainChain's TaskBoard
`0xf72857aABB25Fe1393b57d2356A090A7000ED13e` on BrainChain mainnet (chain 274663), certified as
`Blanc.Lift.BrainChain.Board.code` by the model this kit pins. A task names one theorem of this
file.

A task's record sits at `keccak256(id ‖ 10)`: its first word holds the poster (low 20 bytes), its
second word the bounty (low 16 bytes), the status (byte 24) and the accepted flag (byte 25). An
appeal record sits at `keccak256(id ‖ 11)`: its second word holds the appellant, its third the
appeal bond, and byte 18 of its first word the ruling's payment flag. The premise is that of the
other TaskBoard kits: every reply the frame receives from its own `CALL` and `STATICCALL` nodes
before `N` is shorter than 2^200 bytes (`CallReplies R N`; the EVM's gas rule guarantees it, the
model does not). Each statement is about every `CALL` a
frame running `rule(id, decisionId)` or `ruleAppeal(id, decisionId)` executes (`N` on the frame's
own chain, at an instruction `.exec x`), whether or not the frame later succeeds. In `rule` it is
the release call to the staking contract, the refund to the poster or the fee and payee transfers
of a payout, for a payment flag that is the task's accepted flag as the board read it, or 0, or 1;
the flag and the bounty are read from the world at nodes of the frame's own run (`RunNode`).
In `ruleAppeal` it is also the appeal bond's transfer, to one of four addresses the board stored.
The ruling check's three reads of the DecisionLog are `STATICCALL`s and are not counted. Nothing is
claimed about what the DecisionLog returned, about the stored words being rewritten between
calls, or about which of the allowed flags a given run uses.

`rule_pays_on_ruling` and `ruleAppeal_pays_on_ruling` are proved in
usebrainchain/brainchain-contract-proofs.
-/

namespace BrainChainKit.BoardRuling

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain Blanc.Lift.BrainChain.Board Blanc.Lift.RunReplies

theorem rule_pays_on_ruling {R N : Exec.Deriv}
    (pc : R.pc = 0) (onCode : R.sevm.code = code)
    (stack : R.devm.stack = []) (memory : R.devm.memory = Mem.empty)
    (selector : Sevm.selector R.sevm = ruleSelector)
    (fork : CoveredFork R.sevm.benvStat.fork)
    (replies : CallReplies R N)
    (chain : Exec.Deriv.ParentPrefix R N) {x : Xinst}
    (external : Ninst.At N.sevm.code N.pc (.exec x)) :
    x = .call → ∃ (F₃ F₄ : Exec.Deriv) (pay : B256),
      RunNode R N F₃ ∧
      (pay = acceptedOf (F₃.devm.getStorVal R.sevm.currentTarget
          (taskSlot (Sevm.argWord R.sevm 0) + 1)) ∨ pay = 0 ∨ pay = 1) ∧
      RunNode R N F₄ ∧
      PayOutcome R.sevm N.devm (taskSlot (Sevm.argWord R.sevm 0)) pay
        (F₄.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1)) := sorry

theorem ruleAppeal_pays_on_ruling {R N : Exec.Deriv}
    (pc : R.pc = 0) (onCode : R.sevm.code = code)
    (stack : R.devm.stack = []) (memory : R.devm.memory = Mem.empty)
    (selector : Sevm.selector R.sevm = ruleAppealSelector)
    (fork : CoveredFork R.sevm.benvStat.fork)
    (replies : CallReplies R N)
    (chain : Exec.Deriv.ParentPrefix R N) {x : Xinst}
    (external : Ninst.At N.sevm.code N.pc (.exec x)) :
    x = .call →
      (∃ F : Exec.Deriv, RunNode R N F ∧
        BondOutcome R.sevm F.devm N.devm (taskSlot (Sevm.argWord R.sevm 0))
          (mapSlot (Sevm.argWord R.sevm 0) 11)) ∨
      ∃ (F₃ F₄ : Exec.Deriv) (pay : B256),
        RunNode R N F₃ ∧
        (pay = ruledOf (F₃.devm.getStorVal R.sevm.currentTarget
            (mapSlot (Sevm.argWord R.sevm 0) 11)) ∨
          pay = 0 ∨ pay = 1) ∧
        RunNode R N F₄ ∧
        PayOutcome R.sevm N.devm (taskSlot (Sevm.argWord R.sevm 0)) pay
          (F₄.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1)) := sorry

end BrainChainKit.BoardRuling
