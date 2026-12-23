import Blanc.Lift.BrainChain.Gate.Writes
import Blanc.Lift.BrainChain.Board.Writes
import Blanc.Lift.BrainChain.Executor.Marks
import Blanc.Lift.BrainChain.Board.Transfer
import Blanc.Lift.BrainChain.Board.Finalize
import Blanc.Lift.BrainChain.Board.PaySettle
import Blanc.Lift.BrainChain.Board.FinalizePay
import Blanc.Lift.BrainChain.Board.FinalizeRuled
import Blanc.Lift.BrainChain.Board.FinalizeAppealed
import Blanc.Lift.BrainChain.Board.FinalizeAll
import Blanc.Lift.BrainChain.Board.Ruling
import Blanc.Lift.BrainChain.Board.RuleWalk
import Blanc.Lift.BrainChain.Board.RulePays
import Blanc.Lift.BrainChain.Board.AppealWalk
import Blanc.Lift.BrainChain.Board.AppealPays
import Blanc.Lift.BrainChain.Board.RulePaysLog
import Blanc.Lift.BrainChain.Board.AppealLog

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

/-! TaskBoard payments (`Blanc.Lift.BrainChain.Board`): the transfer helper. -/

namespace Blanc.Lift.BrainChain.Board
open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain

-- BrainChain: Board.tokenWord
example : tokenWord = (0x8ebfece96c0aef7fd23425d846a302a552c8c451 : B256) := rfl

-- BrainChain: Board.addrMask
example : addrMask = Bytes.toB256 [1] <<< (Bytes.toB256 [160]).toNat - Bytes.toB256 [1] := rfl

-- BrainChain: Board.transferInput
example (dst value : B256) :
    transferInput dst value = [0xa9, 0x05, 0x9c, 0xbb] ++ dst.toBytes ++ value.toBytes := rfl

-- BrainChain: Board.TransferAt
example (d : Devm) (tok dst value : B256) :
    TransferAt d tok dst value ↔
      ∃ (g i n o m : B256) (S : List B256), d.stack = g :: tok :: 0 :: i :: n :: o :: m :: S ∧
        (d.memory.read i.toNat n.toNat).1 = transferInput dst value := Iff.rfl

-- BrainChain: Board.safeTransfer_call
example {P : Sevm → Devm → Ninst → Devm → Prop}
    (project : ∀ {s d i d'}, P s d i d' → Ninst.Run s d i d')
    {sevm : Sevm} {b : Devm} {M : Mem} {I : Bytes} {G : Nat} {v tw kw ρ p : B256}
    {S : List B256} {T : Conf}
    (reads : Mem.Reads M I) (wf : Mem.Wf M) (ptr : I.sliceD 64 32 0 = p.toBytes)
    (lo : 96 ≤ p.toNat) (hi : p.toNat + 0x200 < 2 ^ 256)
    (run : Reach P cert.prog sevm ⟨St b (v :: tw :: kw :: ρ :: S) M G, t_36ee_c134, []⟩ T)
    (hT : AtExec T) :
    (∃ f, T.f = .next (.exec .call) f) ∧ T.d.state = b.state ∧
      TransferAt T.d (addrMask &&& (kw &&& addrMask)) (addrMask &&& tw) v :=
  safeTransfer_call project reads wf ptr lo hi run hT

-- BrainChain: Board.mask128
example : mask128 = Bytes.toB256 [1] <<< (Bytes.toB256 [128]).toNat - Bytes.toB256 [1] := rfl

-- BrainChain: Board.stakingTarget
example : stakingTarget = addrMask &&& 0x1fd895474772081b20914839a9dd9042bcb60ff0 := rfl

-- BrainChain: Board.ReleaseCall
example (d : Devm) :
    ReleaseCall d ↔ ∃ (g : B256) (rest : List B256), d.stack = g :: stakingTarget :: rest := Iff.rfl

-- BrainChain: Board.finalizeSelector
example : finalizeSelector = (0x05261aea : B256) := rfl

-- BrainChain: Board.taskSlot
example (id : B256) : taskSlot id = mapSlot id 10 := rfl

-- BrainChain: Board.statusOf
example (w : B256) :
    statusOf w = 0xff &&& (w / 0x1000000000000000000000000000000000000000000000000) := rfl

-- BrainChain: Board.finalize_refunds_poster
example {R N : Exec.Deriv}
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
          (taskSlot (Sevm.argWord R.sevm 0) + 1)) :=
  finalize_refunds_poster pc onCode stack memory selector fork apart hstatus chain external

-- BrainChain: Board.bond114_call
example {P : Sevm → Devm → Ninst → Devm → Prop}
    (project : ∀ {s d i d'}, P s d i d' → Ninst.Run s d i d')
    {sevm : Sevm} {b : Devm} {M : Mem} {G : Nat} {S : List B256} {T : Conf}
    (fork : CoveredFork sevm.benvStat.fork) {a base id ρ q : B256}
    (inv : PtrInv M q) (lo : 96 ≤ q.toNat) (hi : q.toNat + 0x200 < 2 ^ 256)
    (run : Reach P cert.prog sevm ⟨St b (0 :: a :: base :: id :: ρ :: S) M G, t_2f85_c114, []⟩ T)
    (hT : AtExec T) :
    (∃ f, T.f = .next (.exec .call) f) →
      (∀ k, T.d.getStorVal sevm.currentTarget k = b.getStorVal sevm.currentTarget k) ∧
      TransferAt T.d tokenWord (addrMask &&& b.getStorVal sevm.currentTarget (a + Bytes.toB256 [1]))
        (mask128 &&& b.getStorVal sevm.currentTarget (a + Bytes.toB256 [2])) :=
  bond114_call project fork inv lo hi run hT

-- BrainChain: Board.finalize_no_call_status6
example {R N : Exec.Deriv}
    (pc : R.pc = 0) (onCode : R.sevm.code = code)
    (stack : R.devm.stack = []) (memory : R.devm.memory = Mem.empty)
    (selector : Sevm.selector R.sevm = finalizeSelector)
    (fork : CoveredFork R.sevm.benvStat.fork)
    (apart : taskSlot (Sevm.argWord R.sevm 0) + 1 ≠ 0)
    (hstatus : statusOf (R.devm.getStorVal R.sevm.currentTarget
        (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 6)
    (chain : Exec.Deriv.ParentPrefix R N) {x : Xinst}
    (external : Ninst.At N.sevm.code N.pc (.exec x)) :
    x = .call → False :=
  finalize_no_call_status6 pc onCode stack memory selector fork apart hstatus chain external

-- BrainChain: Board.finalize_no_call_status7
example {R N : Exec.Deriv}
    (pc : R.pc = 0) (onCode : R.sevm.code = code)
    (stack : R.devm.stack = []) (memory : R.devm.memory = Mem.empty)
    (selector : Sevm.selector R.sevm = finalizeSelector)
    (fork : CoveredFork R.sevm.benvStat.fork)
    (apart : taskSlot (Sevm.argWord R.sevm 0) + 1 ≠ 0)
    (hstatus : statusOf (R.devm.getStorVal R.sevm.currentTarget
        (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 7)
    (chain : Exec.Deriv.ParentPrefix R N) {x : Xinst}
    (external : Ninst.At N.sevm.code N.pc (.exec x)) :
    x = .call → False :=
  finalize_no_call_status7 pc onCode stack memory selector fork apart hstatus chain external

-- BrainChain: Board.req148_inside
example {P : Sevm → Devm → Ninst → Devm → Prop} {sevm : Sevm} {d : Devm}
    {T : Conf} (run : Reach P cert.prog sevm ⟨d, t_307c_c148, []⟩ T) (hT : AtExec T) :
    ∃ f, T.f = .next (.exec .staticcall) f :=
  req148_inside run hT

-- BrainChain: Board.BondOutcome
example (sevm : Sevm) (b d : Devm) (base a : B256) :
    BondOutcome sevm b d base a ↔
      ∃ s : B256, (s = a + Bytes.toB256 [1] ∨ s = base + Bytes.toB256 [7] ∨ s = base ∨
          s = base + Bytes.toB256 [6]) ∧
        TransferAt d tokenWord (addrMask &&& b.getStorVal sevm.currentTarget s)
          (mask128 &&& b.getStorVal sevm.currentTarget (a + Bytes.toB256 [2])) := Iff.rfl

-- BrainChain: Board.bond114_gen_call
example {P : Sevm → Devm → Ninst → Devm → Prop}
    (project : ∀ {s d i d'}, P s d i d' → Ninst.Run s d i d')
    {sevm : Sevm} {b : Devm} {M : Mem} {G : Nat} {S : List B256} {T : Conf}
    (fork : CoveredFork sevm.benvStat.fork) {x a base id ρ q : B256}
    (inv : PtrInv M q) (lo : 96 ≤ q.toNat) (hi : q.toNat + 0x200 < 2 ^ 256)
    (run : Reach P cert.prog sevm ⟨St b (x :: a :: base :: id :: ρ :: S) M G, t_2f85_c114, []⟩ T)
    (hT : AtExec T) :
    (∃ f, T.f = .next (.exec .call) f) →
      (∀ k, T.d.getStorVal sevm.currentTarget k = b.getStorVal sevm.currentTarget k) ∧
      BondOutcome sevm b T.d base a :=
  bond114_gen_call project fork inv lo hi run hT

end Blanc.Lift.BrainChain.Board
