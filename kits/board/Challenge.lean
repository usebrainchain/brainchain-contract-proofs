import Blanc.Lift.BrainChain.Board.Writes

/-!
# TaskBoard: who can pause the board and who can move its seats

The statements of the TaskBoard kit, about the deployed runtime of BrainChain's TaskBoard
`0xf72857aABB25Fe1393b57d2356A090A7000ED13e` on BrainChain mainnet (chain 274663), certified as
`Blanc.Lift.BrainChain.Board.code` by the model this kit pins. A task names one theorem of this
file.

The premises are those of the GuardianGate kit. The owner is the address in slot 4 and the guardian
the low 20 bytes of slot 5 of the storage the frame starts with; slot 5 also holds the `paused`
flag. `HashSlot sevm 5` says that a slot the call computes with Keccak-256 from its own calldata
came out as 5.

All four are proved in usebrainchain/brainchain-contract-proofs;
`setPaused_requires_guardian_or_owner` is the reference.
-/

namespace BrainChainKit.Board

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.Board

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
