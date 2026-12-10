import Blanc.Lift.BrainChain.V370.Board.Writes
import Blanc.Lift.BrainChain.V370.Board.Finalize
import Blanc.Lift.BrainChain.V370.Board.FinalizeAll
import Blanc.Lift.BrainChain.V370.Board.RulePays
import Blanc.Lift.BrainChain.V370.Board.AppealPays
import Blanc.Lift.BrainChain.V370.Board.RulePaysLog
import Blanc.Lift.BrainChain.V370.Board.AppealLog

/-!
# TaskBoard: who can pause the board and who can move its seats

The statements of the TaskBoard kit, about the deployed runtime of BrainChain's TaskBoard
`0x3927a2df39A0704573D1C00D0C11e3F77fff93Ec` of contract set 3.7.0 on BrainChain testnet (chain 274630), certified as
`Blanc.Lift.BrainChain.V370.Board.code` by the model this kit pins. A task names one theorem of this
file.

The premises are those of the GuardianGate kit. The owner is the address in slot 4 and the guardian
the low 20 bytes of slot 5 of the storage the frame starts with; slot 5 also holds the `paused`
flag. `HashSlot sevm 5` says that a slot the call computes with Keccak-256 from its own calldata
came out as 5.

All four are proved in usebrainchain/brainchain-contract-proofs;
`setPaused_requires_guardian_or_owner` is the reference.
-/

namespace BrainChainKit.Board

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.V370.Board

theorem setPaused_requires_guardian_or_owner {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = setPausedSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :
    F.sevm.caller = guardianIn F.sevm F.devm ∨ F.sevm.caller = ownerIn F.sevm F.devm := sorry

theorem setGuardian_requires_owner {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = setGuardianSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :
    F.sevm.caller = ownerIn F.sevm F.devm := sorry

theorem setOwner_requires_owner {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = setOwnerSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :
    F.sevm.caller = ownerIn F.sevm F.devm := sorry

theorem pausedWord_writes {root node : Exec.Deriv} (pc : root.pc = 0)
    (onCode : root.sevm.code = code) (fork : CoveredFork root.sevm.benvStat.fork)
    (chain : Exec.Deriv.ParentPrefix root node)
    {write : Exec.StorageWrite} (found : Exec.Deriv.successfulSstore? node = some write)
    (slot : write.key = 5) :
    Sevm.selector root.sevm = setPausedSelector ∨ Sevm.selector root.sevm = setGuardianSelector ∨
      Sevm.selector root.sevm = postSelector ∨ HashSlot root.sevm 5 := sorry

end BrainChainKit.Board

/-!
# TaskBoard: where a refund goes

The statement of the TaskBoard payments kit, about the deployed runtime of BrainChain's TaskBoard
`0x3927a2df39A0704573D1C00D0C11e3F77fff93Ec` of contract set 3.7.0 on BrainChain testnet (chain 274630), certified as
`Blanc.Lift.BrainChain.V370.Board.code` by the model this kit pins. A task names one theorem of this
file.

A task's record sits at `keccak256(id ‖ 10)`: its first word holds the poster (low 20 bytes), its
second word the bounty (low 16 bytes) and the status (byte 24). The premises are those of the
GuardianGate kit, with the task stored as Open, Hired or Submitted (status 1, 2 or 3) and the
record's second word not in slot 0, which the reentrancy guard writes. The statement is about
every `CALL` a frame running `finalize(id)` executes (`N` on the frame's own chain, at an
instruction `.exec x`), whether or not the frame later succeeds: it is the release call to the
staking contract, or a transfer on the payment token `0x8ebf…c451` to the poster, as the record
stands at the call, of the bounty as the record stood when `finalize` started. Nothing is claimed
about other statuses, and nothing about the poster field being rewritten between calls.

`finalize_refunds_poster` is proved in usebrainchain/brainchain-contract-proofs and is the reference.
-/

namespace BrainChainKit.BoardPayments

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.V370.Board

theorem finalize_refunds_poster {R N : Exec.Deriv}
    (pc : R.pc = 0) (onCode : R.sevm.code = code)
    (stack : R.devm.stack = []) (memory : R.devm.memory = Mem.empty)
    (selector : Sevm.selector R.sevm = finalizeSelector)
    (fork : CoveredFork R.sevm.benvStat.fork)
    (apart : taskSlot (Sevm.argWord R.sevm 0) + 1 ≠ 0)
    (hstatus : statusOf (R.devm.getStorVal R.sevm.currentTarget
        (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 1 ∨
      statusOf (R.devm.getStorVal R.sevm.currentTarget
        (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 2 ∨
      statusOf (R.devm.getStorVal R.sevm.currentTarget
        (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 3)
    (chain : Exec.Deriv.ParentPrefix R N) {x : Xinst}
    (external : Ninst.At N.sevm.code N.pc (.exec x)) :
    x = .call → ReleaseCall N.devm ∨
      TransferAt N.devm tokenWord
        (addrMask &&& N.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0)))
        (mask128 &&& R.devm.getStorVal R.sevm.currentTarget
          (taskSlot (Sevm.argWord R.sevm 0) + 1)) := sorry

end BrainChainKit.BoardPayments

/-!
# TaskBoard: a task is paid only on acceptance

The statement of the TaskBoard acceptance kit, about the deployed runtime of BrainChain's TaskBoard
`0x3927a2df39A0704573D1C00D0C11e3F77fff93Ec` of contract set 3.7.0 on BrainChain testnet (chain 274630), certified as
`Blanc.Lift.BrainChain.V370.Board.code` by the model this kit pins. A task names one theorem of this
file.

A task's record sits at `keccak256(id ‖ 10)`: its first word holds the poster (low 20 bytes), its
second word the bounty (low 16 bytes), the status (byte 24) and the accepted flag (byte 25). An
appeal record sits at `keccak256(id ‖ 11)`: its second word holds the appellant, its third the
appeal bond, and byte 18 of its first word the ruling's payment flag. The premises are those of
the GuardianGate kit, with the task stored in a status from 1 to 9, the record slots not in slot 0
(which the reentrancy guard writes) and no reply to a `CALL` or `STATICCALL` of the frame 2^200
bytes or longer (the EVM's gas rule guarantees it; the model does not). The statement is about
every `CALL` a frame running `finalize(id)` executes (`N` on the frame's own chain, at an
instruction `.exec x`), whether or not the frame later succeeds: by the stored status it is the
release call to the staking contract, a refund to the poster, the fee and payee transfers of a
payout (only when the stored accepted or ruling flag is nonzero), or the appeal bond's transfer to
the appellant. A task stored as Paid or Refunded (6, 7) makes no call. Nothing is claimed about
the record fields being rewritten between calls, nor about the ruling flag and the bounty an
appealed task's settlement reads after its bond transfer.

`finalize_pays_on_acceptance` is proved in usebrainchain/brainchain-contract-proofs and is the
reference.
-/

namespace BrainChainKit.BoardAcceptance

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.V370.Board

theorem finalize_pays_on_acceptance {R N : Exec.Deriv}
    (pc : R.pc = 0) (onCode : R.sevm.code = code)
    (stack : R.devm.stack = []) (memory : R.devm.memory = Mem.empty)
    (selector : Sevm.selector R.sevm = finalizeSelector)
    (fork : CoveredFork R.sevm.benvStat.fork)
    (apart : taskSlot (Sevm.argWord R.sevm 0) + 1 ≠ 0)
    (apart12 : mapSlot (Sevm.argWord R.sevm 0) 12 ≠ 0)
    (hstatus : statusOf (R.devm.getStorVal R.sevm.currentTarget
        (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 1 ∨
      statusOf (R.devm.getStorVal R.sevm.currentTarget
        (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 2 ∨
      statusOf (R.devm.getStorVal R.sevm.currentTarget
        (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 3 ∨
      statusOf (R.devm.getStorVal R.sevm.currentTarget
        (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 4 ∨
      statusOf (R.devm.getStorVal R.sevm.currentTarget
        (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 5 ∨
      statusOf (R.devm.getStorVal R.sevm.currentTarget
        (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 6 ∨
      statusOf (R.devm.getStorVal R.sevm.currentTarget
        (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 7 ∨
      statusOf (R.devm.getStorVal R.sevm.currentTarget
        (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 8 ∨
      statusOf (R.devm.getStorVal R.sevm.currentTarget
        (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 9)
    (hrep : ∀ {d d' : Devm}, Ninst.Run R.sevm d (.exec .call) d' → d'.returnData.length < 2 ^ 200)
    (hrepS : ∀ {d d' : Devm}, Ninst.Run R.sevm d (.exec .staticcall) d' → d'.returnData.length < 2 ^ 200)
    (chain : Exec.Deriv.ParentPrefix R N) {x : Xinst}
    (external : Ninst.At N.sevm.code N.pc (.exec x)) :
    x = .call →
      (((statusOf (R.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 1 ∨
        statusOf (R.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 2 ∨
        statusOf (R.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 3) ∧
        (ReleaseCall N.devm ∨
          TransferAt N.devm tokenWord
            (addrMask &&& N.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0)))
            (mask128 &&& R.devm.getStorVal R.sevm.currentTarget
              (taskSlot (Sevm.argWord R.sevm 0) + 1)))) ∨
      ((statusOf (R.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 4 ∨
        statusOf (R.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 5) ∧
        PayOutcome R.sevm N.devm (taskSlot (Sevm.argWord R.sevm 0))
          (acceptedOf (R.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1)))
          (R.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1))) ∨
      (statusOf (R.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 8 ∧
        PayOutcome R.sevm N.devm (taskSlot (Sevm.argWord R.sevm 0))
          (ruledOf (R.devm.getStorVal R.sevm.currentTarget (mapSlot (Sevm.argWord R.sevm 0) 12)))
          (R.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1))) ∨
      (statusOf (R.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 9 ∧
        AppealOutcome R.sevm N.devm (taskSlot (Sevm.argWord R.sevm 0))
          (mapSlot (Sevm.argWord R.sevm 0) 12))) := sorry

end BrainChainKit.BoardAcceptance

/-!
# TaskBoard: a ruling pays only as its flag allows

The statements of the TaskBoard ruling kit, about the deployed runtime of BrainChain's TaskBoard
`0x3927a2df39A0704573D1C00D0C11e3F77fff93Ec` of contract set 3.7.0 on BrainChain testnet (chain 274630), certified as
`Blanc.Lift.BrainChain.V370.Board.code` by the model this kit pins. A task names one theorem of this
file.

A task's record sits at `keccak256(id ‖ 10)`: its first word holds the poster (low 20 bytes), its
second word the bounty (low 16 bytes), the status (byte 24) and the accepted flag (byte 25). An
appeal record sits at `keccak256(id ‖ 11)`: its second word holds the appellant, its third the
appeal bond, and byte 18 of its first word the ruling's payment flag. The premises are those of the
other TaskBoard kits: no reply to a `CALL` or `STATICCALL` of the frame is 2^200 bytes or longer
(the EVM's gas rule guarantees it; the model does not). Each statement is about every `CALL` a
frame running `rule(id, decisionId)` or `ruleAppeal(id, decisionId)` executes (`N` on the frame's
own chain, at an instruction `.exec x`), whether or not the frame later succeeds. In `rule` it is
the release call to the staking contract, the refund to the poster or the fee and payee transfers
of a payout, for a payment flag that is the task's accepted flag as the board read it, or 0, or 1.
In `ruleAppeal` it is also the appeal bond's transfer, to one of four addresses the board stored.
The ruling check's three reads of the DecisionLog are `STATICCALL`s and are not counted. Nothing is
claimed about what the DecisionLog returned, about the stored words being rewritten between
calls, or about which of the allowed flags a given run uses.

`rule_pays_on_ruling` and `ruleAppeal_pays_on_ruling` are proved in
usebrainchain/brainchain-contract-proofs.
-/

namespace BrainChainKit.BoardRuling

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.V370.Board

theorem rule_pays_on_ruling {R N : Exec.Deriv}
    (pc : R.pc = 0) (onCode : R.sevm.code = code)
    (stack : R.devm.stack = []) (memory : R.devm.memory = Mem.empty)
    (selector : Sevm.selector R.sevm = ruleSelector)
    (fork : CoveredFork R.sevm.benvStat.fork)
    (hrep : ∀ {d d' : Devm}, Ninst.Run R.sevm d (.exec .call) d' → d'.returnData.length < 2 ^ 200)
    (hrepS : ∀ {d d' : Devm}, Ninst.Run R.sevm d (.exec .staticcall) d' → d'.returnData.length < 2 ^ 200)
    (chain : Exec.Deriv.ParentPrefix R N) {x : Xinst}
    (external : Ninst.At N.sevm.code N.pc (.exec x)) :
    x = .call → ∃ (d3 d4 : Devm) (pay : B256),
      (pay = acceptedOf (d3.getStorVal R.sevm.currentTarget
          (taskSlot (Sevm.argWord R.sevm 0) + 1)) ∨ pay = 0 ∨ pay = 1) ∧
      PayOutcome R.sevm N.devm (taskSlot (Sevm.argWord R.sevm 0)) pay
        (d4.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1)) := sorry

theorem ruleAppeal_pays_on_ruling {R N : Exec.Deriv}
    (pc : R.pc = 0) (onCode : R.sevm.code = code)
    (stack : R.devm.stack = []) (memory : R.devm.memory = Mem.empty)
    (selector : Sevm.selector R.sevm = ruleAppealSelector)
    (fork : CoveredFork R.sevm.benvStat.fork)
    (hrep : ∀ {d d' : Devm}, Ninst.Run R.sevm d (.exec .call) d' → d'.returnData.length < 2 ^ 200)
    (hrepS : ∀ {d d' : Devm}, Ninst.Run R.sevm d (.exec .staticcall) d' → d'.returnData.length < 2 ^ 200)
    (chain : Exec.Deriv.ParentPrefix R N) {x : Xinst}
    (external : Ninst.At N.sevm.code N.pc (.exec x)) :
    x = .call →
      (∃ b' : Devm, BondOutcome R.sevm b' N.devm (taskSlot (Sevm.argWord R.sevm 0))
        (mapSlot (Sevm.argWord R.sevm 0) 12)) ∨
      ∃ (d3 d4 : Devm) (pay : B256),
        (pay = ruledOf (d3.getStorVal R.sevm.currentTarget (mapSlot (Sevm.argWord R.sevm 0) 12)) ∨
          pay = 0 ∨ pay = 1) ∧
        PayOutcome R.sevm N.devm (taskSlot (Sevm.argWord R.sevm 0)) pay
          (d4.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1)) := sorry

end BrainChainKit.BoardRuling

/-!
# TaskBoard: a ruling pays only as the DecisionLog's record says

The statements of the TaskBoard ruling-by-record kit, about the deployed runtime of BrainChain's
TaskBoard `0x3927a2df39A0704573D1C00D0C11e3F77fff93Ec` of contract set 3.7.0 on BrainChain testnet (chain 274630),
certified as `Blanc.Lift.BrainChain.V370.Board.code` by the model this kit pins. A task names one theorem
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

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.V370.Board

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
            (mapSlot (Sevm.argWord R.sevm 0) 12)) ∨
          ∃ (d3 d4 : Devm) (pay : B256),
            AppealFlag R.sevm d3 (Sevm.argWord R.sevm 0) out2 pay ∧
            PayOutcome R.sevm N.devm (taskSlot (Sevm.argWord R.sevm 0)) pay
              (d4.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1))) := sorry

end BrainChainKit.BoardRulingLog
