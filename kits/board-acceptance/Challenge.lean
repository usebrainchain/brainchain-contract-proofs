import Blanc.Lift.BrainChain.Board.FinalizeAll

/-!
# TaskBoard: a task is paid only on acceptance

The statement of the TaskBoard acceptance kit, about the deployed runtime of BrainChain's TaskBoard
`0xf72857aABB25Fe1393b57d2356A090A7000ED13e` on BrainChain mainnet (chain 274663), certified as
`Blanc.Lift.BrainChain.Board.code` by the model this kit pins. A task names one theorem of this
file.

A task's record sits at `keccak256(id ‖ 10)`: its first word holds the poster (low 20 bytes), its
second word the bounty (low 16 bytes), the status (byte 24) and the accepted flag (byte 25). An
appeal record sits at `keccak256(id ‖ 11)`: its second word holds the appellant, its third the
appeal bond, and byte 18 of its first word the ruling's payment flag. The premises are those of
the GuardianGate kit, with the task stored in a status from 1 to 9, the record slots not in slot 0
(which the reentrancy guard writes) and every reply the frame receives from its own `CALL` and
`STATICCALL` nodes before `N` shorter than 2^200 bytes (`CallReplies R N`; the EVM's gas rule
guarantees it, the model does not). The statement is about
every `CALL` a frame running `finalize(id)` executes (`N` on the frame's own chain, at an
instruction `.exec x`), whether or not the frame later succeeds: by the stored status it is the
release call to the staking contract, a refund to the poster, the fee and payee transfers of a
payout (only when the stored accepted or ruling flag is nonzero), or the appeal bond's transfer to
the appellant. A task stored as Paid or Refunded (6, 7) makes no call. Nothing is claimed about
the record fields being rewritten between calls. The ruling flag and the bounty an appealed task's
settlement reads after its bond transfer are read from the world at a node of the frame's own run
(`RunNode`), and are not claimed to equal what `finalize` started with.

`finalize_pays_on_acceptance` is proved in usebrainchain/brainchain-contract-proofs and is the
reference.
-/

namespace BrainChainKit.BoardAcceptance

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain Blanc.Lift.BrainChain.Board Blanc.Lift.RunReplies

theorem finalize_pays_on_acceptance {R N : Exec.Deriv}
    (pc : R.pc = 0) (onCode : R.sevm.code = code)
    (stack : R.devm.stack = []) (memory : R.devm.memory = Mem.empty)
    (selector : Sevm.selector R.sevm = finalizeSelector)
    (fork : CoveredFork R.sevm.benvStat.fork)
    (apart : taskSlot (Sevm.argWord R.sevm 0) + 1 ≠ 0)
    (apart11 : mapSlot (Sevm.argWord R.sevm 0) 11 ≠ 0)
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
    (replies : CallReplies R N)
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
          (ruledOf (R.devm.getStorVal R.sevm.currentTarget (mapSlot (Sevm.argWord R.sevm 0) 11)))
          (R.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1))) ∨
      (statusOf (R.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 9 ∧
        AppealOutcome R N (taskSlot (Sevm.argWord R.sevm 0))
          (mapSlot (Sevm.argWord R.sevm 0) 11))) := sorry

end BrainChainKit.BoardAcceptance
