import Blanc.Lift.BrainChain.Gate.Writes
import Blanc.Lift.BrainChain.Board.Writes
import Blanc.Lift.BrainChain.Executor.Marks

/-!
# The exact statements, pinned

Each `example` below restates one definition or theorem in full and is discharged by that
constant alone, so this file elaborates only if every statement is exactly as written here (up to
definitional unfolding). A theorem weakened in the source, or a definition its statement unfolds
to that changed, makes this file fail. `check.sh` elaborates it against the freshly built modules.
-/

/-! GuardianGate (`Blanc.Lift.BrainChain.Gate`). -/

namespace Blanc.Lift.BrainChain.Gate
open Jaune Blanc Blanc.Lift Blanc.Lift.WriteSite

-- BrainChain: Gate.safe
example : safe = (0xdfefbdbf680568e8dc44abbbd657c0701964cc8c : Adr) := rfl

-- BrainChain: Gate.watcherIn
example (sevm : Sevm) (b : Devm) :
    watcherIn sevm b = (b.getStorVal sevm.currentTarget 0).toAdr := rfl

-- BrainChain: Gate.setPausedSelector
example : setPausedSelector = (0x5b95e0a6 : B256) := rfl

-- BrainChain: Gate.vetoSelector
example : vetoSelector = (0xb9180682 : B256) := rfl

-- BrainChain: Gate.setWatcherSelector
example : setWatcherSelector = (0x24f48bc5 : B256) := rfl

-- BrainChain: Gate.cert_check
example : Cert.check code cert = true := cert_check

-- BrainChain: Gate.jumps_ok
example : Cert.jumpsOk code cert = true := jumps_ok

-- BrainChain: Gate.setPaused_requires_safe_or_watcher
example {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = setPausedSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :
    F.sevm.caller = safe ∨
      (Sevm.argWord F.sevm 0 ≠ 0 ∧ F.sevm.caller = watcherIn F.sevm F.devm) :=
  setPaused_requires_safe_or_watcher pc onCode stack memory selector success fork

-- BrainChain: Gate.unpause_requires_safe
example {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = setPausedSelector)
    (unpause : Sevm.argWord F.sevm 0 = 0)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :
    F.sevm.caller = safe :=
  unpause_requires_safe pc onCode stack memory selector unpause success fork

-- BrainChain: Gate.veto_requires_safe_or_watcher
example {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = vetoSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :
    F.sevm.caller = safe ∨ F.sevm.caller = watcherIn F.sevm F.devm :=
  veto_requires_safe_or_watcher pc onCode stack memory selector success fork

-- BrainChain: Gate.setWatcher_requires_safe
example {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = setWatcherSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :
    F.sevm.caller = safe :=
  setWatcher_requires_safe pc onCode stack memory selector success fork

-- BrainChain: Gate.storage_writes
example {root node : Exec.Deriv} (pc : root.pc = 0)
    (onCode : root.sevm.code = code) (fork : CoveredFork root.sevm.benvStat.fork)
    (chain : Exec.Deriv.ParentPrefix root node)
    {write : Exec.StorageWrite} (found : Exec.Deriv.successfulSstore? node = some write) :
    write.key = 0 ∧ Sevm.selector root.sevm = setWatcherSelector ∧ root.sevm.caller = safe :=
  storage_writes pc onCode fork chain found

end Blanc.Lift.BrainChain.Gate

/-! TaskBoard (`Blanc.Lift.BrainChain.Board`). -/

namespace Blanc.Lift.BrainChain.Board
open Jaune Blanc Blanc.Lift Blanc.Lift.WriteSite

-- BrainChain: Board.ownerIn
example (sevm : Sevm) (b : Devm) :
    ownerIn sevm b = (b.getStorVal sevm.currentTarget 4).toAdr := rfl

-- BrainChain: Board.guardianIn
example (sevm : Sevm) (b : Devm) :
    guardianIn sevm b = (b.getStorVal sevm.currentTarget 5).toAdr := rfl

-- BrainChain: Board.setPausedSelector
example : setPausedSelector = (0x16c38b3c : B256) := rfl

-- BrainChain: Board.setGuardianSelector
example : setGuardianSelector = (0x8a0dac4a : B256) := rfl

-- BrainChain: Board.setOwnerSelector
example : setOwnerSelector = (0x13af4035 : B256) := rfl

-- BrainChain: Board.postSelector
example : postSelector = (0xff6a51ce : B256) := rfl

-- BrainChain: Board.HashSlot
example (sevm : Sevm) (w : B256) :
    HashSlot sevm w = ∃ site ∈ wsRoot BoardWs.implWsAnn, hashShaped site.slot = true ∧
      w = site.slot.eval (Env.root sevm) := rfl

-- BrainChain: Board.hashShaped
example (t : Term) : hashShaped t = (t.known && match t with
    | .kecc _ _ => true
    | .op2 .add (.kecc _ _) (.const _) => true
    | _ => false) := rfl

-- BrainChain: Board.cert_check
example : Cert.check code cert = true := cert_check

-- BrainChain: Board.jumps_ok
example : Cert.jumpsOk code cert = true := jumps_ok

-- BrainChain: Board.setPaused_requires_guardian_or_owner
example {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = setPausedSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :
    F.sevm.caller = guardianIn F.sevm F.devm ∨ F.sevm.caller = ownerIn F.sevm F.devm :=
  setPaused_requires_guardian_or_owner pc onCode stack memory selector success fork

-- BrainChain: Board.setGuardian_requires_owner
example {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = setGuardianSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :
    F.sevm.caller = ownerIn F.sevm F.devm :=
  setGuardian_requires_owner pc onCode stack memory selector success fork

-- BrainChain: Board.setOwner_requires_owner
example {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = setOwnerSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :
    F.sevm.caller = ownerIn F.sevm F.devm :=
  setOwner_requires_owner pc onCode stack memory selector success fork

-- BrainChain: Board.pausedWord_writes
example {root node : Exec.Deriv} (pc : root.pc = 0)
    (onCode : root.sevm.code = code) (fork : CoveredFork root.sevm.benvStat.fork)
    (chain : Exec.Deriv.ParentPrefix root node)
    {write : Exec.StorageWrite} (found : Exec.Deriv.successfulSstore? node = some write)
    (slot : write.key = 5) :
    Sevm.selector root.sevm = setPausedSelector ∨ Sevm.selector root.sevm = setGuardianSelector ∨
      Sevm.selector root.sevm = postSelector ∨ HashSlot root.sevm 5 :=
  pausedWord_writes pc onCode fork chain found slot

end Blanc.Lift.BrainChain.Board

/-! DecisionExecutor (`Blanc.Lift.BrainChain.Executor`). -/

namespace Blanc.Lift.BrainChain.Executor
open Jaune Blanc Blanc.Lift

-- BrainChain: Executor.decisions
example : decisions = (0x53e0137e45c8bac1018802ad36060cdda3b159f0 : Adr) := rfl

-- BrainChain: Executor.ownerData
example : ownerData = [0x8d, 0xa5, 0xcb, 0x5b] := rfl

-- BrainChain: Executor.guardianIn
example (sevm : Sevm) (b : Devm) :
    guardianIn sevm b = (b.getStorVal sevm.currentTarget 3).toAdr := rfl

-- BrainChain: Executor.vetoSelector
example : vetoSelector = (0x1d28dec7 : B256) := rfl

-- BrainChain: Executor.clearVetoSelector
example : clearVetoSelector = (0x24736a1d : B256) := rfl

-- BrainChain: Executor.setGuardianSelector
example : setGuardianSelector = (0x8a0dac4a : B256) := rfl

-- BrainChain: Executor.executeSelector
example : executeSelector = (0xfe0d94c1 : B256) := rfl

-- BrainChain: Executor.changeSlot
example (id : B256) : changeSlot id = mapSlot id 7 := rfl

-- BrainChain: Executor.flagsWord
example (sevm : Sevm) (b : Devm) (id : B256) :
    flagsWord sevm b id = b.getStorVal sevm.currentTarget (changeSlot id + 2) := rfl

-- BrainChain: Executor.etaOf
example (w : B256) : etaOf w = 0xffffffffffffffff &&& w := rfl

-- BrainChain: Executor.executedOf
example (w : B256) : executedOf w = 0xff &&& (w / 0x10000000000000000) := rfl

-- BrainChain: Executor.vetoedOf
example (w : B256) : vetoedOf w = 0xff &&& (w / 0x1000000000000000000) := rfl

-- BrainChain: Executor.cert_check
example : Cert.check code cert = true := cert_check

-- BrainChain: Executor.jumps_ok
example : Cert.jumpsOk code cert = true := jumps_ok

-- BrainChain: Executor.veto_requires_guardian
example {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = vetoSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :
    F.sevm.caller = guardianIn F.sevm F.devm :=
  veto_requires_guardian pc onCode stack memory selector success fork

-- BrainChain: Executor.clearVeto_requires_admin
example {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = clearVetoSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :
    ∃ out : Bytes, StaticAnswered F.sevm F.devm decisions ownerData out ∧ 32 ≤ out.length ∧
      Bytes.toB256 (out.take 32) = F.sevm.caller.toB256 :=
  clearVeto_requires_admin pc onCode stack memory selector success fork

-- BrainChain: Executor.setGuardian_requires_admin
example {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = setGuardianSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :
    ∃ out : Bytes, StaticAnswered F.sevm F.devm decisions ownerData out ∧ 32 ≤ out.length ∧
      Bytes.toB256 (out.take 32) = F.sevm.caller.toB256 :=
  setGuardian_requires_admin pc onCode stack memory selector success fork

-- BrainChain: Executor.execute_requires_open_change
example {F : Exec.Deriv} {post : Devm}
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
        (etaOf (flagsWord F.sevm F.devm (Sevm.argWord F.sevm 0))).toNat + 1209600 :=
  execute_requires_open_change pc onCode stack memory selector success fork apart

-- BrainChain: Executor.markExecuted
example (w : B256) :
    markExecuted w = 0x10000000000000000 ||| (~~~0xff0000000000000000 &&& w) := rfl

-- BrainChain: Executor.execute_marks_before_call
example {R N : Exec.Deriv}
    (pc : R.pc = 0) (onCode : R.sevm.code = code)
    (stack : R.devm.stack = []) (memory : R.devm.memory = Mem.empty)
    (selector : Sevm.selector R.sevm = executeSelector)
    (fork : CoveredFork R.sevm.benvStat.fork)
    (apart : changeSlot (Sevm.argWord R.sevm 0) + 2 ≠ 0)
    (chain : Exec.Deriv.ParentPrefix R N) {x : Xinst}
    (external : Ninst.At N.sevm.code N.pc (.exec x)) :
    x = .call ∧
      N.devm.getStorVal R.sevm.currentTarget (changeSlot (Sevm.argWord R.sevm 0) + 2) =
        markExecuted (flagsWord R.sevm R.devm (Sevm.argWord R.sevm 0)) :=
  execute_marks_before_call pc onCode stack memory selector fork apart chain external

end Blanc.Lift.BrainChain.Executor
