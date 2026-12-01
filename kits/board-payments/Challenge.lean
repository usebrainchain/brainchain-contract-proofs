import Blanc.Lift.BrainChain.Board.Finalize

/-!
# TaskBoard: where a refund goes

The statement of the TaskBoard payments kit, about the deployed runtime of BrainChain's TaskBoard
`0xf72857aABB25Fe1393b57d2356A090A7000ED13e` on BrainChain mainnet (chain 274663), certified as
`Blanc.Lift.BrainChain.Board.code` by the model this kit pins. A task names one theorem of this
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

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.Board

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
