import Blanc.Lift.BrainChain.V370.Gate.Writes

/-!
# GuardianGate: who can pause, unpause, veto and replace the watcher

The statements of the GuardianGate kit, about the deployed runtime of BrainChain's GuardianGate
`0xF5F004c9B5485bf0e96646ccf76bCdAC5Eec4A1C` of contract set 3.7.0 on BrainChain testnet (chain 274630), certified as
`Blanc.Lift.BrainChain.V370.Gate.code` by the model this kit pins. A task names one theorem of this
file.

Each theorem is about one execution frame `F` running those bytes from pc 0 with an empty stack
and empty memory, on a fork Blanc covers, that finishes normally in `post` (`storage_writes`: every
`SSTORE` a frame running them executes). The owners' account is the gate's immutable
`0x8d4b5d7e287ddf83c440a19b2dd6037f58723660`; the watcher is the address in slot 0 of the storage
the frame starts with. Nothing is assumed about the caller, the call value, the calldata past the
selector, the storage or the rest of the world.

All five are proved in usebrainchain/brainchain-contract-proofs; `setPaused_requires_safe_or_watcher`
is the reference.
-/

namespace BrainChainKit.Gate

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.V370.Gate

theorem setPaused_requires_safe_or_watcher {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = setPausedSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :
    F.sevm.caller = safe ∨
      (Sevm.argWord F.sevm 0 ≠ 0 ∧ F.sevm.caller = watcherIn F.sevm F.devm) := sorry

theorem unpause_requires_safe {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = setPausedSelector)
    (unpause : Sevm.argWord F.sevm 0 = 0)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :
    F.sevm.caller = safe := sorry

theorem veto_requires_safe_or_watcher {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = vetoSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :
    F.sevm.caller = safe ∨ F.sevm.caller = watcherIn F.sevm F.devm := sorry

theorem setWatcher_requires_safe {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = setWatcherSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :
    F.sevm.caller = safe := sorry

theorem storage_writes {root node : Exec.Deriv} (pc : root.pc = 0)
    (onCode : root.sevm.code = code) (fork : CoveredFork root.sevm.benvStat.fork)
    (chain : Exec.Deriv.ParentPrefix root node)
    {write : Exec.StorageWrite} (found : Exec.Deriv.successfulSstore? node = some write) :
    write.key = 0 ∧ Sevm.selector root.sevm = setWatcherSelector ∧ root.sevm.caller = safe := sorry

end BrainChainKit.Gate
