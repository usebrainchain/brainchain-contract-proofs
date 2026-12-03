import Blanc.Lift.BrainChain.Board.RulePaysLog
import Blanc.Lift.BrainChain.Board.AppealLog

/-!
# TaskBoard: a ruling pays only as the DecisionLog's record says

The statements of the TaskBoard ruling-by-record kit, about the deployed runtime of BrainChain's
TaskBoard `0xf72857aABB25Fe1393b57d2356A090A7000ED13e` on BrainChain mainnet (chain 274663),
certified as `Blanc.Lift.BrainChain.Board.code` by the model this kit pins. A task names one theorem
of this file.

Each statement is about every `CALL` a frame running `rule(id, decisionId)` or
`ruleAppeal(id, decisionId)` executes (`N` on the frame's own chain, at an instruction `.exec x`),
whether or not the frame later succeeds, under the premise of the other TaskBoard kits: no reply to a
`CALL` or `STATICCALL` of the frame is 2^200 bytes or longer (the EVM's gas rule guarantees it; the
model does not).

The ruling check makes three `STATICCALL`s to the DecisionLog at `decisionLogAdr`: `brain()`, then
`get(decisionId)`, then the confirmation read `latestOf(subject, 3)`. The statements say that each was
a successful call with the calldata shown, that the first reply names the caller, that the second
reply is at least 192 bytes, and that the third reply is the decision id. `RulingFlag` and
`AppealFlag` then state the payment flag as a function of the second reply: its confidence word
(word 4) against the task's threshold (bits 208 to 223 of the task's slot-7 word), then its answer
word (word 3). In `rule` a confident record pays exactly when its answer is 1 and an unconfident one
leaves the task's accepted flag. In `ruleAppeal` a confident record reverses the standing ruling's flag
exactly when its answer and the standing flag disagree. The bounty is the one the board stored when
the settlement began. Not claimed: the record's subject word, the stored words' history, which of the
two flag cases a given run takes, and in `ruleAppeal` the recipient of the bond.

`rule_pays_on_ruling_by_log` and `ruleAppeal_pays_on_ruling_by_log` are proved in
usebrainchain/brainchain-contract-proofs.
-/

namespace BrainChainKit.BoardRulingLog

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.Board

theorem rule_pays_on_ruling_by_log {R N : Exec.Deriv}
    (pc : R.pc = 0) (onCode : R.sevm.code = code)
    (stack : R.devm.stack = []) (memory : R.devm.memory = Mem.empty)
    (selector : Sevm.selector R.sevm = ruleSelector)
    (fork : CoveredFork R.sevm.benvStat.fork)
    (hrep : ∀ {d d' : Devm}, Ninst.Run R.sevm d (.exec .call) d' → d'.returnData.length < 2 ^ 200)
    (hrepS : ∀ {d d' : Devm}, Ninst.Run R.sevm d (.exec .staticcall) d' → d'.returnData.length < 2 ^ 200)
    (chain : Exec.Deriv.ParentPrefix R N) {x : Xinst}
    (external : Ninst.At N.sevm.code N.pc (.exec x)) :
    x = .call → ∃ (d3 d4 : Devm) (pay : B256) (out1 out2 : Bytes),
      RulingFlag R.sevm d3 (Sevm.argWord R.sevm 0) out2 pay ∧
      PayOutcome R.sevm N.devm (taskSlot (Sevm.argWord R.sevm 0)) pay
        (d4.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1)) ∧
      0xc0 ≤ out2.length ∧ addrMask &&& R.sevm.caller.toB256 = addrMask &&& logWordAt out1 0 ∧
      (∃ b1, StaticAnswered R.sevm b1 decisionLogAdr [0xf9, 0x56, 0xd3, 0xaf] out1) ∧
      (∃ b2, StaticAnswered R.sevm b2 decisionLogAdr
        ([0x95, 0x07, 0xd3, 0x9a] ++ (Sevm.argWord R.sevm 1).toBytes) out2) ∧
      ∃ (out3 : Bytes) (s : B256), (∃ b3, StaticAnswered R.sevm b3 decisionLogAdr
        ([0x53, 0x96, 0xf4, 0xe8] ++ s.toBytes ++ (Bytes.toB256 [3]).toBytes) out3) ∧
        logWordAt out3 0 = Sevm.argWord R.sevm 1 := sorry

theorem ruleAppeal_pays_on_ruling_by_log {R N : Exec.Deriv}
    (pc : R.pc = 0) (onCode : R.sevm.code = code)
    (stack : R.devm.stack = []) (memory : R.devm.memory = Mem.empty)
    (selector : Sevm.selector R.sevm = ruleAppealSelector)
    (fork : CoveredFork R.sevm.benvStat.fork)
    (hrep : ∀ {d d' : Devm}, Ninst.Run R.sevm d (.exec .call) d' → d'.returnData.length < 2 ^ 200)
    (hrepS : ∀ {d d' : Devm}, Ninst.Run R.sevm d (.exec .staticcall) d' → d'.returnData.length < 2 ^ 200)
    (chain : Exec.Deriv.ParentPrefix R N) {x : Xinst}
    (external : Ninst.At N.sevm.code N.pc (.exec x)) :
    x = .call →
      ∃ (out1 out2 : Bytes), 0xc0 ≤ out2.length ∧
        addrMask &&& R.sevm.caller.toB256 = addrMask &&& logWordAt out1 0 ∧
        (∃ b1, StaticAnswered R.sevm b1 decisionLogAdr [0xf9, 0x56, 0xd3, 0xaf] out1) ∧
        (∃ b2, StaticAnswered R.sevm b2 decisionLogAdr
          ([0x95, 0x07, 0xd3, 0x9a] ++ (Sevm.argWord R.sevm 1).toBytes) out2) ∧
        (∃ (out3 : Bytes) (s : B256), (∃ b3, StaticAnswered R.sevm b3 decisionLogAdr
          ([0x53, 0x96, 0xf4, 0xe8] ++ s.toBytes ++ (Bytes.toB256 [3]).toBytes) out3) ∧
          logWordAt out3 0 = Sevm.argWord R.sevm 1) ∧
        ((∃ b' : Devm, BondOutcome R.sevm b' N.devm (taskSlot (Sevm.argWord R.sevm 0))
            (mapSlot (Sevm.argWord R.sevm 0) 11)) ∨
          ∃ (d3 d4 : Devm) (pay : B256),
            AppealFlag R.sevm d3 (Sevm.argWord R.sevm 0) out2 pay ∧
            PayOutcome R.sevm N.devm (taskSlot (Sevm.argWord R.sevm 0)) pay
              (d4.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1))) := sorry

end BrainChainKit.BoardRulingLog
