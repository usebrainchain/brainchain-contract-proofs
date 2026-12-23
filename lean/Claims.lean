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
import Blanc.Lift.BrainChain.Board.Premises
import Blanc.Lift.BrainChain.Board.FinalizeSettled
import Blanc.Lift.BrainChain.Witness.Lemmas
import Blanc.Lift.BrainChain.Witness.BoardGuards
import Blanc.Lift.BrainChain.Witness.Gate
import Blanc.Lift.BrainChain.Witness.Executor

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

/-! Replies and nodes of a frame's own run (`Blanc.Lift.RunReplies`): the premise and the
conclusions of the payment theorems speak of these. -/

namespace Blanc.Lift.RunReplies
open Jaune Blanc Blanc.Lift

-- BrainChain: RunReplies.CallReplies
example (R N : Exec.Deriv) :
    CallReplies R N ↔
      ∀ {M M' : Exec.Deriv} {x : Xinst}, Exec.Deriv.ParentPrefix R M → Exec.Deriv.ParentStep M' M →
        Exec.Deriv.ParentPrefix M' N → (x = .call ∨ x = .staticcall) →
        Ninst.At M.sevm.code M.pc (.exec x) → M'.devm.returnData.length < 2 ^ 200 := Iff.rfl

-- BrainChain: RunReplies.RunNode
example (R N F : Exec.Deriv) :
    RunNode R N F ↔ Exec.Deriv.ParentPrefix R F ∧ Exec.Deriv.ParentPrefix F N := Iff.rfl

-- BrainChain: RunReplies.StaticReply
example (R N : Exec.Deriv) (t : Adr) (input out : Bytes) :
    StaticReply R N t input out ↔
      ∃ F F' : Exec.Deriv, Exec.Deriv.ParentPrefix R F ∧ Exec.Deriv.ParentStep F' F ∧
        Exec.Deriv.ParentPrefix F' N ∧ Ninst.At F.sevm.code F.pc (.exec .staticcall) ∧
        F'.devm.returnData = out ∧ StaticAnswered R.sevm F.devm t input out := Iff.rfl

-- BrainChain: RunReplies.StaticStep
example (P : Sevm → Devm → Ninst → Devm → Prop) (sevm : Sevm) (t : Adr) (input out : Bytes) :
    StaticStep P sevm t input out ↔
      ∃ c c' : Devm, P sevm c (.exec .staticcall) c' ∧ c'.returnData = out ∧
        StaticAnswered sevm c t input out := Iff.rfl

-- BrainChain: RunReplies.CallReplies.refl
example (R : Exec.Deriv) : CallReplies R R := CallReplies.refl R

end Blanc.Lift.RunReplies

/-! TaskBoard payments (`Blanc.Lift.BrainChain.Board`): the transfer helper. -/

namespace Blanc.Lift.BrainChain.Board
open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain Blanc.Lift.RunReplies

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

-- BrainChain: Board.settle_refund
example {P : Sevm → Devm → Ninst → Devm → Prop}
    (project : ∀ {s d i d'}, P s d i d' → Ninst.Run s d i d')
    {sevm : Sevm} {b : Devm} {M : Mem} {G : Nat} {S : List B256} {T : Conf}
    (fork : CoveredFork sevm.benvStat.fork) {a0 base id ρ p : B256}
    {K : List SFunc} {E : List Nat} (hE : ExecFreeSet cert.prog E = true)
    (hL : ∀ k ∈ [135, 173, 158, 5, 29], k ∈ E)
    (hK : ∀ s ∈ K, s.execFreeIn E = true)
    (inv : PtrInv M p) (lo : 96 ≤ p.toNat) (hp : p.toNat < 2 ^ 160)
    (run : Reach P cert.prog sevm ⟨St b (a0 :: 0 :: base :: id :: ρ :: S) M G, t_2ba4_c107, K⟩ T)
    (hT : AtExec T) :
    (∃ f, T.f = .next (.exec .call) f) → ReleaseCall T.d ∨
      TransferAt T.d tokenWord (addrMask &&& T.d.getStorVal sevm.currentTarget base)
        (mask128 &&& b.getStorVal sevm.currentTarget (base + Bytes.toB256 [1])) :=
  settle_refund project fork hE hL hK inv lo hp run hT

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

-- BrainChain: Board.feeOf
example (w bounty : B256) :
    feeOf w bounty = (Bytes.toB256 [255, 255] &&& w / Bytes.toB256 [1] <<< (Bytes.toB256 [160]).toNat) *
      (bounty &&& mask128) / Bytes.toB256 [39, 16] := rfl

-- BrainChain: Board.safeTransfer_returned
example {P : Sevm → Devm → Ninst → Devm → Prop}
    (project : ∀ {s d i d'}, P s d i d' → Ninst.Run s d i d')
    {sevm : Sevm} {b : Devm} {M : Mem} {I : Bytes} {G : Nat} (fork : CoveredFork sevm.benvStat.fork)
    {v tw kw ρ p : B256} {S : List B256} {D : Devm}
    (hrep : ∀ {d d' : Devm}, P sevm d (.exec .call) d' → d'.returnData.length < 2 ^ 200)
    (reads : Mem.Reads M I) (wf : Mem.Wf M) (ptr : I.sliceD 64 32 0 = p.toBytes)
    (lo : 96 ≤ p.toNat) (hi : p.toNat + 2 ^ 201 + 0x200 < 2 ^ 256)
    (run : SFunc.RunP P cert.prog sevm (St b (v :: tw :: kw :: ρ :: S) M G) t_36ee_c134
      (.returned D)) :
    ∃ (d3 : Devm) (M' : Mem) (G' : Nat) (q : B256), D = St d3 S M' G' ∧ PtrInv M' q ∧
      96 ≤ q.toNat ∧ q.toNat ≤ p.toNat + 2 ^ 201 :=
  safeTransfer_returned project fork hrep reads wf ptr lo hi run

-- BrainChain: Board.settle_pay
example {P : Sevm → Devm → Ninst → Devm → Prop}
    (project : ∀ {s d i d'}, P s d i d' → Ninst.Run s d i d')
    {sevm : Sevm} {b : Devm} {M : Mem} {G : Nat} {T : Conf} {S : List B256}
    (fork : CoveredFork sevm.benvStat.fork)
    (hrep : ∀ {d d' : Devm}, P sevm d (.exec .call) d' → d'.returnData.length < 2 ^ 200)
    (hrepS : ∀ {d d' : Devm}, P sevm d (.exec .staticcall) d' → d'.returnData.length < 2 ^ 200)
    {a0 pay base id ρ p : B256} {K : List SFunc} {E : List Nat}
    (hE : ExecFreeSet cert.prog E = true)
    (hL : ∀ k ∈ [173, 158, 5, 29, 132, 133, 136, 50], k ∈ E)
    (hK : ∀ s ∈ K, s.execFreeIn E = true)
    (inv : PtrInv M p) (lo : 96 ≤ p.toNat) (hp : p.toNat < 2 ^ 160) (hpay : pay ≠ 0)
    (run : Reach P cert.prog sevm ⟨St b (a0 :: pay :: base :: id :: ρ :: S) M G, t_2ba4_c107, K⟩ T)
    (hT : AtExec T) :
    (∃ f, T.f = .next (.exec .call) f) → ReleaseCall T.d ∨ ∃ w : B256,
      TransferAt T.d tokenWord (addrMask &&& T.d.getStorVal sevm.currentTarget (base + Bytes.toB256 [7]))
        (feeOf w (mask128 &&& b.getStorVal sevm.currentTarget (base + Bytes.toB256 [1])) &&& mask128) ∨
      TransferAt T.d tokenWord (addrMask &&& T.d.getStorVal sevm.currentTarget (base + Bytes.toB256 [6]))
        (mask128 &&& ((mask128 &&& (mask128 &&& b.getStorVal sevm.currentTarget (base + Bytes.toB256 [1]))) -
          (mask128 &&& feeOf w (mask128 &&& b.getStorVal sevm.currentTarget (base + Bytes.toB256 [1]))))) :=
  settle_pay project fork hrep hrepS hE hL hK inv lo hp hpay run hT

-- BrainChain: Board.acceptedOf
example (w : B256) :
    acceptedOf w = 0xff &&& (w / (Bytes.toB256 [1, 0]).bexp (Bytes.toB256 [25])) := rfl

-- BrainChain: Board.PayOutcome
example (sevm : Sevm) (d : Devm) (base pay bounty : B256) :
    PayOutcome sevm d base pay bounty ↔
      ReleaseCall d ∨
      (pay = 0 ∧ TransferAt d tokenWord (addrMask &&& d.getStorVal sevm.currentTarget base)
        (mask128 &&& bounty)) ∨
      (pay ≠ 0 ∧ ∃ w : B256,
        TransferAt d tokenWord (addrMask &&& d.getStorVal sevm.currentTarget (base + Bytes.toB256 [7]))
          (feeOf w (mask128 &&& bounty) &&& mask128) ∨
        TransferAt d tokenWord (addrMask &&& d.getStorVal sevm.currentTarget (base + Bytes.toB256 [6]))
          (mask128 &&& ((mask128 &&& (mask128 &&& bounty)) -
            (mask128 &&& feeOf w (mask128 &&& bounty))))) := Iff.rfl

-- BrainChain: Board.finalize_pays_graded
example {R N : Exec.Deriv}
    (pc : R.pc = 0) (onCode : R.sevm.code = code)
    (stack : R.devm.stack = []) (memory : R.devm.memory = Mem.empty)
    (selector : Sevm.selector R.sevm = finalizeSelector)
    (fork : CoveredFork R.sevm.benvStat.fork)
    (apart : taskSlot (Sevm.argWord R.sevm 0) + 1 ≠ 0)
    (hstatus : statusOf (R.devm.getStorVal R.sevm.currentTarget
        (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 4)
    (replies : CallReplies R N)
    (chain : Exec.Deriv.ParentPrefix R N) {x : Xinst}
    (external : Ninst.At N.sevm.code N.pc (.exec x)) :
    x = .call → PayOutcome R.sevm N.devm (taskSlot (Sevm.argWord R.sevm 0))
      (acceptedOf (R.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1)))
      (R.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1)) :=
  finalize_pays_graded pc onCode stack memory selector fork apart hstatus replies chain external

-- BrainChain: Board.finalize_pays_disputed
example {R N : Exec.Deriv}
    (pc : R.pc = 0) (onCode : R.sevm.code = code)
    (stack : R.devm.stack = []) (memory : R.devm.memory = Mem.empty)
    (selector : Sevm.selector R.sevm = finalizeSelector)
    (fork : CoveredFork R.sevm.benvStat.fork)
    (apart : taskSlot (Sevm.argWord R.sevm 0) + 1 ≠ 0)
    (hstatus : statusOf (R.devm.getStorVal R.sevm.currentTarget
        (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 5)
    (replies : CallReplies R N)
    (chain : Exec.Deriv.ParentPrefix R N) {x : Xinst}
    (external : Ninst.At N.sevm.code N.pc (.exec x)) :
    x = .call → PayOutcome R.sevm N.devm (taskSlot (Sevm.argWord R.sevm 0))
      (acceptedOf (R.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1)))
      (R.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1)) :=
  finalize_pays_disputed pc onCode stack memory selector fork apart hstatus replies chain external

-- BrainChain: Board.ruledOf
example (w : B256) :
    ruledOf w = Bytes.toB256 [255] &&& (w / Bytes.toB256 [1] <<< (Bytes.toB256 [144]).toNat) := rfl

-- BrainChain: Board.finalize_pays_ruled
example {R N : Exec.Deriv}
    (pc : R.pc = 0) (onCode : R.sevm.code = code)
    (stack : R.devm.stack = []) (memory : R.devm.memory = Mem.empty)
    (selector : Sevm.selector R.sevm = finalizeSelector)
    (fork : CoveredFork R.sevm.benvStat.fork)
    (apart : taskSlot (Sevm.argWord R.sevm 0) + 1 ≠ 0)
    (hstatus : statusOf (R.devm.getStorVal R.sevm.currentTarget
        (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 8)
    (apart11 : mapSlot (Sevm.argWord R.sevm 0) 11 ≠ 0)
    (replies : CallReplies R N)
    (chain : Exec.Deriv.ParentPrefix R N) {x : Xinst}
    (external : Ninst.At N.sevm.code N.pc (.exec x)) :
    x = .call → PayOutcome R.sevm N.devm (taskSlot (Sevm.argWord R.sevm 0))
      (ruledOf (R.devm.getStorVal R.sevm.currentTarget (mapSlot (Sevm.argWord R.sevm 0) 11)))
      (R.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1)) :=
  finalize_pays_ruled pc onCode stack memory selector fork apart hstatus apart11 replies chain external

-- BrainChain: Board.AppealOutcome
example (R N : Exec.Deriv) (base a : B256) :
    AppealOutcome R N base a =
      (TransferAt N.devm tokenWord
          (addrMask &&& N.devm.getStorVal R.sevm.currentTarget (a + Bytes.toB256 [1]))
          (mask128 &&& N.devm.getStorVal R.sevm.currentTarget (a + Bytes.toB256 [2])) ∨
        ∃ F : Exec.Deriv, RunNode R N F ∧
          PayOutcome R.sevm N.devm base (ruledOf (F.devm.getStorVal R.sevm.currentTarget a))
            (F.devm.getStorVal R.sevm.currentTarget (base + Bytes.toB256 [1]))) := rfl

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

-- BrainChain: Board.finalize_pays_appealed
example {R N : Exec.Deriv}
    (pc : R.pc = 0) (onCode : R.sevm.code = code)
    (stack : R.devm.stack = []) (memory : R.devm.memory = Mem.empty)
    (selector : Sevm.selector R.sevm = finalizeSelector)
    (fork : CoveredFork R.sevm.benvStat.fork)
    (apart : taskSlot (Sevm.argWord R.sevm 0) + 1 ≠ 0)
    (hstatus : statusOf (R.devm.getStorVal R.sevm.currentTarget
        (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 9)
    (replies : CallReplies R N)
    (chain : Exec.Deriv.ParentPrefix R N) {x : Xinst}
    (external : Ninst.At N.sevm.code N.pc (.exec x)) :
    x = .call → AppealOutcome R N (taskSlot (Sevm.argWord R.sevm 0))
      (mapSlot (Sevm.argWord R.sevm 0) 11) :=
  finalize_pays_appealed pc onCode stack memory selector fork apart hstatus replies chain external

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

-- BrainChain: Board.finalize_pays_on_acceptance
example {R N : Exec.Deriv}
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
          (mapSlot (Sevm.argWord R.sevm 0) 11))) :=
  finalize_pays_on_acceptance pc onCode stack memory selector fork apart apart11 hstatus replies chain external

-- BrainChain: Board.req148_returned
example {P : Sevm → Devm → Ninst → Devm → Prop}
    (project : ∀ {s d i d'}, P s d i d' → Ninst.Run s d i d')
    {sevm : Sevm} {b : Devm} {M : Mem} {G : Nat} {S : List B256}
    (fork : CoveredFork sevm.benvStat.fork)
    (hrepS : ∀ {d d' : Devm}, P sevm d (.exec .staticcall) d' → d'.returnData.length < 2 ^ 200)
    {D : Devm} {x0 x1 x2 x3 ρ p : B256} (inv : PtrInv M p) (lo : 96 ≤ p.toNat)
    (hp : p.toNat < 2 ^ 239)
    (run : SFunc.RunP P cert.prog sevm (St b (x0 :: x1 :: x2 :: x3 :: ρ :: S) M G) t_307c_c148
      (.returned D)) :
    ∃ (d2 : Devm) (M' : Mem) (G' : Nat) (r q : B256), D = St d2 (r :: S) M' G' ∧
      PtrInv M' q ∧ 96 ≤ q.toNat ∧ q.toNat ≤ p.toNat + 2 ^ 203 :=
  req148_returned project fork hrepS inv lo hp run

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

-- BrainChain: Board.bond114_gen_returned
example {P : Sevm → Devm → Ninst → Devm → Prop}
    (project : ∀ {s d i d'}, P s d i d' → Ninst.Run s d i d')
    {sevm : Sevm} {b : Devm} {M : Mem} {G : Nat} {S : List B256}
    (fork : CoveredFork sevm.benvStat.fork)
    (hrep : ∀ {d d' : Devm}, P sevm d (.exec .call) d' → d'.returnData.length < 2 ^ 200)
    {x a base id ρ q : B256} {D : Devm}
    (inv : PtrInv M q) (lo : 96 ≤ q.toNat) (hi : q.toNat + 2 ^ 201 + 0x200 < 2 ^ 256)
    (run : SFunc.RunP P cert.prog sevm (St b (x :: a :: base :: id :: ρ :: S) M G) t_2f85_c114
      (.returned D)) :
    ∃ (d3 : Devm) (M' : Mem) (G' : Nat) (q' : B256), D = St d3 S M' G' ∧ PtrInv M' q' ∧
      96 ≤ q'.toNat ∧ q'.toNat ≤ q.toNat + 2 ^ 201 :=
  bond114_gen_returned project fork hrep inv lo hi run

-- BrainChain: Board.ruleSelector
example : ruleSelector = 0x311a6c56 := rfl

-- BrainChain: Board.rule_pays_on_ruling
example {R N : Exec.Deriv}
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
        (F₄.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1)) :=
  rule_pays_on_ruling pc onCode stack memory selector fork replies chain external

-- BrainChain: Board.ruleAppealSelector
example : ruleAppealSelector = 0x2347d4d5 := rfl

-- BrainChain: Board.ruleAppeal_pays_on_ruling
example {R N : Exec.Deriv}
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
          (F₄.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1)) :=
  ruleAppeal_pays_on_ruling pc onCode stack memory selector fork replies chain external

-- BrainChain: Board.decisionLogWord
example : decisionLogWord = Bytes.toB256 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x53, 0xe0, 0x13, 0x7e,
    0x45, 0xc8, 0xba, 0xc1, 0x01, 0x88, 0x02, 0xad, 0x36, 0x06, 0x0c, 0xdd, 0xa3, 0xb1, 0x59, 0xf0] :=
  rfl

-- BrainChain: Board.decisionLogAdr
example : decisionLogAdr = decisionLogWord.toAdr := rfl

-- BrainChain: Board.logWordAt
example (out : Bytes) (k : Nat) : logWordAt out k = Bytes.toB256 (out.sliceD (32 * k) 32 0) := rfl

-- BrainChain: Board.confidenceOf
example (w : B256) : confidenceOf w = w &&& Bytes.toB256 [255, 255] := rfl

-- BrainChain: Board.thresholdOf
example (w : B256) : thresholdOf w =
    Bytes.toB256 [255, 255] &&& (w / Bytes.toB256 [1] <<< (Bytes.toB256 [208]).toNat) := rfl

-- BrainChain: Board.RulingFlag
example (sevm : Sevm) (d3 : Devm) (tid : B256) (out : Bytes) (pay : B256) :
    RulingFlag sevm d3 tid out pay ↔
      (confidenceOf (logWordAt out 4) <
          thresholdOf (d3.getStorVal sevm.currentTarget (taskSlot tid + Bytes.toB256 [7])) ∧
        pay = acceptedOf (d3.getStorVal sevm.currentTarget (taskSlot tid + Bytes.toB256 [1]))) ∨
      (¬ confidenceOf (logWordAt out 4) <
          thresholdOf (d3.getStorVal sevm.currentTarget (taskSlot tid + Bytes.toB256 [7])) ∧
        pay = B256.eqCheck (Bytes.toB256 [1]) (logWordAt out 3)) := Iff.rfl

-- BrainChain: Board.req148F_returned
example {P : Sevm → Devm → Ninst → Devm → Prop}
    (project : ∀ {s d i d'}, P s d i d' → Ninst.Run s d i d')
    {sevm : Sevm} {b : Devm} {M : Mem} {G : Nat} {S : List B256}
    (fork : CoveredFork sevm.benvStat.fork)
    (hrepS : ∀ {d d' : Devm}, P sevm d (.exec .staticcall) d' → d'.returnData.length < 2 ^ 200)
    {D : Devm} {x0 x1 x2 x3 ρ p : B256} (inv : PtrInv M p) (lo : 96 ≤ p.toNat)
    (hp : p.toNat < 2 ^ 239)
    (run : SFunc.RunP P cert.prog sevm (St b (x0 :: x1 :: x2 :: x3 :: ρ :: S) M G) t_307c_c148
      (.returned D)) :
    ∃ (d2 : Devm) (M' : Mem) (G' : Nat) (r q : B256) (out1 out2 : Bytes),
      D = St d2 (r :: S) M' G' ∧
      PtrInvF M' q [⟨r.toNat + 0x60, (logWordAt out2 3).toBytes, True⟩,
        ⟨r.toNat + 0x80, (logWordAt out2 4).toBytes, True⟩] ∧
      96 ≤ q.toNat ∧ q.toNat ≤ p.toNat + 2 ^ 203 ∧ 0xc0 ≤ out2.length ∧ r.toNat < 2 ^ 250 ∧
      addrMask &&& sevm.caller.toB256 = addrMask &&& logWordAt out1 0 ∧
      StaticStep P sevm decisionLogAdr [0xf9, 0x56, 0xd3, 0xaf] out1 ∧
      StaticStep P sevm decisionLogAdr ([0x95, 0x07, 0xd3, 0x9a] ++ x3.toBytes) out2 ∧
      ∃ (out3 : Bytes) (s : B256), StaticStep P sevm decisionLogAdr
        ([0x53, 0x96, 0xf4, 0xe8] ++ s.toBytes ++ x2.toBytes) out3 ∧ logWordAt out3 0 = x3 :=
  req148F_returned project fork hrepS inv lo hp run

-- BrainChain: Board.rule_pays_on_ruling_by_log
example {R N : Exec.Deriv}
    (pc : R.pc = 0) (onCode : R.sevm.code = code)
    (stack : R.devm.stack = []) (memory : R.devm.memory = Mem.empty)
    (selector : Sevm.selector R.sevm = ruleSelector)
    (fork : CoveredFork R.sevm.benvStat.fork)
    (replies : CallReplies R N)
    (chain : Exec.Deriv.ParentPrefix R N) {x : Xinst}
    (external : Ninst.At N.sevm.code N.pc (.exec x)) :
    x = .call → ∃ (F₃ F₄ : Exec.Deriv) (pay : B256) (out1 out2 : Bytes),
      RunNode R N F₃ ∧ RulingFlag R.sevm F₃.devm (Sevm.argWord R.sevm 0) out2 pay ∧
      RunNode R N F₄ ∧
      PayOutcome R.sevm N.devm (taskSlot (Sevm.argWord R.sevm 0)) pay
        (F₄.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1)) ∧
      0xc0 ≤ out2.length ∧ addrMask &&& R.sevm.caller.toB256 = addrMask &&& logWordAt out1 0 ∧
      StaticReply R N decisionLogAdr [0xf9, 0x56, 0xd3, 0xaf] out1 ∧
      StaticReply R N decisionLogAdr
        ([0x95, 0x07, 0xd3, 0x9a] ++ (Sevm.argWord R.sevm 1).toBytes) out2 ∧
      ∃ (out3 : Bytes) (s : B256), StaticReply R N decisionLogAdr
        ([0x53, 0x96, 0xf4, 0xe8] ++ s.toBytes ++ (Bytes.toB256 [3]).toBytes) out3 ∧
        logWordAt out3 0 = Sevm.argWord R.sevm 1 :=
  rule_pays_on_ruling_by_log pc onCode stack memory selector fork replies chain external

-- BrainChain: Board.flipOf
example (ans pays : B256) : flipOf ans pays =
    B256.eqCheck (B256.eqCheck (B256.eqCheck ans (Bytes.toB256 [1]))
      (B256.eqCheck (B256.eqCheck pays 0) 0)) 0 := rfl

-- BrainChain: Board.AppealFlag
example (sevm : Sevm) (d3 : Devm) (tid : B256) (out : Bytes) (pay : B256) :
    AppealFlag sevm d3 tid out pay ↔
      (¬ confidenceOf (logWordAt out 4) <
          thresholdOf (d3.getStorVal sevm.currentTarget (taskSlot tid + Bytes.toB256 [7])) ∧
        flipOf (logWordAt out 3) (ruledOf (d3.getStorVal sevm.currentTarget
          (mapSlot tid (Bytes.toB256 [11])))) ≠ 0 ∧
        pay = B256.eqCheck (ruledOf (d3.getStorVal sevm.currentTarget
          (mapSlot tid (Bytes.toB256 [11])))) 0) ∨
      ((confidenceOf (logWordAt out 4) <
          thresholdOf (d3.getStorVal sevm.currentTarget (taskSlot tid + Bytes.toB256 [7])) ∨
        flipOf (logWordAt out 3) (ruledOf (d3.getStorVal sevm.currentTarget
          (mapSlot tid (Bytes.toB256 [11])))) = 0) ∧
        pay = ruledOf (d3.getStorVal sevm.currentTarget (mapSlot tid (Bytes.toB256 [11])))) := Iff.rfl

-- BrainChain: Board.ruleAppeal_pays_on_ruling_by_log
example {R N : Exec.Deriv}
    (pc : R.pc = 0) (onCode : R.sevm.code = code)
    (stack : R.devm.stack = []) (memory : R.devm.memory = Mem.empty)
    (selector : Sevm.selector R.sevm = ruleAppealSelector)
    (fork : CoveredFork R.sevm.benvStat.fork)
    (replies : CallReplies R N)
    (chain : Exec.Deriv.ParentPrefix R N) {x : Xinst}
    (external : Ninst.At N.sevm.code N.pc (.exec x)) :
    x = .call →
      ∃ (out1 out2 : Bytes), 0xc0 ≤ out2.length ∧
        addrMask &&& R.sevm.caller.toB256 = addrMask &&& logWordAt out1 0 ∧
        StaticReply R N decisionLogAdr [0xf9, 0x56, 0xd3, 0xaf] out1 ∧
        StaticReply R N decisionLogAdr
          ([0x95, 0x07, 0xd3, 0x9a] ++ (Sevm.argWord R.sevm 1).toBytes) out2 ∧
        (∃ (out3 : Bytes) (s : B256), StaticReply R N decisionLogAdr
          ([0x53, 0x96, 0xf4, 0xe8] ++ s.toBytes ++ (Bytes.toB256 [3]).toBytes) out3 ∧
          logWordAt out3 0 = Sevm.argWord R.sevm 1) ∧
        ((∃ F : Exec.Deriv, RunNode R N F ∧
            BondOutcome R.sevm F.devm N.devm (taskSlot (Sevm.argWord R.sevm 0))
              (mapSlot (Sevm.argWord R.sevm 0) 11)) ∨
          ∃ (F₃ F₄ : Exec.Deriv) (pay : B256),
            RunNode R N F₃ ∧ AppealFlag R.sevm F₃.devm (Sevm.argWord R.sevm 0) out2 pay ∧
            RunNode R N F₄ ∧
            PayOutcome R.sevm N.devm (taskSlot (Sevm.argWord R.sevm 0)) pay
              (F₄.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1))) :=
  ruleAppeal_pays_on_ruling_by_log pc onCode stack memory selector fork replies chain external

/-! The run-free reply bound the payment theorems used to assume is false for any frame that can
still call (`Blanc.Lift.BrainChain.Board.Premises`). -/

-- BrainChain: Board.runFree_replies_refuted
example {R : Exec.Deriv} (fork : CoveredFork R.sevm.benvStat.fork) (depth : R.sevm.depth ≠ 0) :
    (¬ ∀ {d d' : Devm}, Ninst.Run R.sevm d (.exec .call) d' → d'.returnData.length < 2 ^ 200) ∧
    (¬ ∀ {d d' : Devm}, Ninst.Run R.sevm d (.exec .staticcall) d' →
      d'.returnData.length < 2 ^ 200) :=
  runFree_replies_refuted fork depth

/-! Finalizing a paid or refunded task never reaches an external instruction. The pinned
`finalize_no_call_status6` and `finalize_no_call_status7` take as a premise that their frame
reaches one, which no such frame does, so they say nothing; these two state what holds. -/

-- BrainChain: Board.finalize_never_calls_status6
example {R N : Exec.Deriv}
    (pc : R.pc = 0) (onCode : R.sevm.code = code)
    (stack : R.devm.stack = []) (memory : R.devm.memory = Mem.empty)
    (selector : Sevm.selector R.sevm = finalizeSelector)
    (fork : CoveredFork R.sevm.benvStat.fork)
    (apart : taskSlot (Sevm.argWord R.sevm 0) + 1 ≠ 0)
    (hstatus : statusOf (R.devm.getStorVal R.sevm.currentTarget
        (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 6)
    (chain : Exec.Deriv.ParentPrefix R N) :
    ∀ x, ¬ Ninst.At N.sevm.code N.pc (.exec x) :=
  finalize_never_calls_status6 pc onCode stack memory selector fork apart hstatus chain

-- BrainChain: Board.finalize_never_calls_status7
example {R N : Exec.Deriv}
    (pc : R.pc = 0) (onCode : R.sevm.code = code)
    (stack : R.devm.stack = []) (memory : R.devm.memory = Mem.empty)
    (selector : Sevm.selector R.sevm = finalizeSelector)
    (fork : CoveredFork R.sevm.benvStat.fork)
    (apart : taskSlot (Sevm.argWord R.sevm 0) + 1 ≠ 0)
    (hstatus : statusOf (R.devm.getStorVal R.sevm.currentTarget
        (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 7)
    (chain : Exec.Deriv.ParentPrefix R N) :
    ∀ x, ¬ Ninst.At N.sevm.code N.pc (.exec x) :=
  finalize_never_calls_status7 pc onCode stack memory selector fork apart hstatus chain

end Blanc.Lift.BrainChain.Board

/-! Witnesses (`Blanc.Lift.BrainChain.Witness`). For each theorem above, `_satisfiable` states
that all its premises hold at once and `_exercised` that they hold in the case the theorem is
about, both in runs of the deployed bytes: the frame enters the contract's code from a world that
holds the contracts it calls, and every step is Jaune's. -/

namespace Blanc.Lift.BrainChain.Witness
open Jaune Blanc Blanc.Lift

-- BrainChain: Witness.ShortRun
example (sevm : Sevm) (d : Devm) (n : Ninst) (d' : Devm) :
    ShortRun sevm d n d' ↔ Ninst.Run sevm d n d' ∧ d'.returnData.length < 2 ^ 200 := Iff.rfl

end Blanc.Lift.BrainChain.Witness

namespace Blanc.Lift.BrainChain.Witness.Board
open Jaune Blanc Blanc.Lift

-- BrainChain: Witness.Board.poster
example : poster = 0x000000000000000000000000000000000000a11c := rfl

-- BrainChain: Witness.Board.payee
example : payee = 0x000000000000000000000000000000000000b0b0 := rfl

-- BrainChain: Witness.Board.appellant
example : appellant = 0x000000000000000000000000000000000000a99e := rfl

end Blanc.Lift.BrainChain.Witness.Board

namespace Blanc.Lift.BrainChain.Witness.Executor
open Jaune Blanc Blanc.Lift

-- BrainChain: Witness.Executor.keeper
example : keeper = 0x000000000000000000000000000000000000c0de := rfl

end Blanc.Lift.BrainChain.Witness.Executor


namespace Blanc.Lift.BrainChain.Witness.Board
open Jaune Blanc Blanc.Lift Blanc.Lift.Witness Blanc.Lift.NodeWalk Blanc.Lift.BrainChain.Board
open Blanc.Lift.BrainChain.Witness Blanc.Lift.RunReplies

-- BrainChain: Witness.Board.finalize_pays_graded_exercised
example :
    ∃ R N : Exec.Deriv,
      (R.pc = 0 ∧ R.sevm.code = code ∧ R.devm.stack = [] ∧ R.devm.memory = Mem.empty ∧
        Sevm.selector R.sevm = finalizeSelector ∧ CoveredFork R.sevm.benvStat.fork ∧
        taskSlot (Sevm.argWord R.sevm 0) + 1 ≠ 0 ∧
        statusOf (R.devm.getStorVal R.sevm.currentTarget
          (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 4 ∧
        CallReplies R N ∧ Exec.Deriv.ParentPrefix R N ∧
        Ninst.At N.sevm.code N.pc (.exec .call)) ∧
      acceptedOf (R.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 1 ∧
      TransferAt N.devm tokenWord payee.toB256 1000 :=
  finalize_pays_graded_exercised

-- BrainChain: Witness.Board.finalize_pays_graded_satisfiable
example :
    ∃ (R N : Exec.Deriv) (x : Xinst),
      R.pc = 0 ∧ R.sevm.code = code ∧ R.devm.stack = [] ∧ R.devm.memory = Mem.empty ∧
        Sevm.selector R.sevm = finalizeSelector ∧ CoveredFork R.sevm.benvStat.fork ∧
        taskSlot (Sevm.argWord R.sevm 0) + 1 ≠ 0 ∧
        statusOf (R.devm.getStorVal R.sevm.currentTarget
          (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 4 ∧
        CallReplies R N ∧ Exec.Deriv.ParentPrefix R N ∧
        Ninst.At N.sevm.code N.pc (.exec x) :=
  finalize_pays_graded_satisfiable

-- BrainChain: Witness.Board.finalize_pays_disputed_exercised
example :
    ∃ R N : Exec.Deriv,
      (R.pc = 0 ∧ R.sevm.code = code ∧ R.devm.stack = [] ∧ R.devm.memory = Mem.empty ∧
        Sevm.selector R.sevm = finalizeSelector ∧ CoveredFork R.sevm.benvStat.fork ∧
        taskSlot (Sevm.argWord R.sevm 0) + 1 ≠ 0 ∧
        statusOf (R.devm.getStorVal R.sevm.currentTarget
          (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 5 ∧
        CallReplies R N ∧ Exec.Deriv.ParentPrefix R N ∧
        Ninst.At N.sevm.code N.pc (.exec .call)) ∧
      acceptedOf (R.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 1 ∧
      TransferAt N.devm tokenWord payee.toB256 1000 :=
  finalize_pays_disputed_exercised

-- BrainChain: Witness.Board.finalize_pays_disputed_satisfiable
example :
    ∃ (R N : Exec.Deriv) (x : Xinst),
      R.pc = 0 ∧ R.sevm.code = code ∧ R.devm.stack = [] ∧ R.devm.memory = Mem.empty ∧
        Sevm.selector R.sevm = finalizeSelector ∧ CoveredFork R.sevm.benvStat.fork ∧
        taskSlot (Sevm.argWord R.sevm 0) + 1 ≠ 0 ∧
        statusOf (R.devm.getStorVal R.sevm.currentTarget
          (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 5 ∧
        CallReplies R N ∧ Exec.Deriv.ParentPrefix R N ∧
        Ninst.At N.sevm.code N.pc (.exec x) :=
  finalize_pays_disputed_satisfiable

-- BrainChain: Witness.Board.finalize_pays_ruled_exercised
example :
    ∃ R N : Exec.Deriv,
      (R.pc = 0 ∧ R.sevm.code = code ∧ R.devm.stack = [] ∧ R.devm.memory = Mem.empty ∧
        Sevm.selector R.sevm = finalizeSelector ∧ CoveredFork R.sevm.benvStat.fork ∧
        taskSlot (Sevm.argWord R.sevm 0) + 1 ≠ 0 ∧
        statusOf (R.devm.getStorVal R.sevm.currentTarget
          (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 8 ∧
        mapSlot (Sevm.argWord R.sevm 0) 11 ≠ 0 ∧
        CallReplies R N ∧ Exec.Deriv.ParentPrefix R N ∧
        Ninst.At N.sevm.code N.pc (.exec .call)) ∧
      ruledOf (R.devm.getStorVal R.sevm.currentTarget (mapSlot (Sevm.argWord R.sevm 0) 11)) = 1 ∧
      TransferAt N.devm tokenWord payee.toB256 1000 :=
  finalize_pays_ruled_exercised

-- BrainChain: Witness.Board.finalize_pays_ruled_satisfiable
example :
    ∃ (R N : Exec.Deriv) (x : Xinst),
      R.pc = 0 ∧ R.sevm.code = code ∧ R.devm.stack = [] ∧ R.devm.memory = Mem.empty ∧
        Sevm.selector R.sevm = finalizeSelector ∧ CoveredFork R.sevm.benvStat.fork ∧
        taskSlot (Sevm.argWord R.sevm 0) + 1 ≠ 0 ∧
        statusOf (R.devm.getStorVal R.sevm.currentTarget
          (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 8 ∧
        mapSlot (Sevm.argWord R.sevm 0) 11 ≠ 0 ∧
        CallReplies R N ∧ Exec.Deriv.ParentPrefix R N ∧
        Ninst.At N.sevm.code N.pc (.exec x) :=
  finalize_pays_ruled_satisfiable

-- BrainChain: Witness.Board.finalize_pays_appealed_exercised
example :
    ∃ R N : Exec.Deriv,
      (R.pc = 0 ∧ R.sevm.code = code ∧ R.devm.stack = [] ∧ R.devm.memory = Mem.empty ∧
        Sevm.selector R.sevm = finalizeSelector ∧ CoveredFork R.sevm.benvStat.fork ∧
        taskSlot (Sevm.argWord R.sevm 0) + 1 ≠ 0 ∧
        statusOf (R.devm.getStorVal R.sevm.currentTarget
          (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 9 ∧
        CallReplies R N ∧ Exec.Deriv.ParentPrefix R N ∧
        Ninst.At N.sevm.code N.pc (.exec .call)) ∧
      ruledOf (R.devm.getStorVal R.sevm.currentTarget (mapSlot (Sevm.argWord R.sevm 0) 11)) = 1 ∧
      TransferAt N.devm tokenWord payee.toB256 1000 :=
  finalize_pays_appealed_exercised

-- BrainChain: Witness.Board.finalize_pays_appealed_satisfiable
example :
    ∃ (R N : Exec.Deriv) (x : Xinst),
      R.pc = 0 ∧ R.sevm.code = code ∧ R.devm.stack = [] ∧ R.devm.memory = Mem.empty ∧
        Sevm.selector R.sevm = finalizeSelector ∧ CoveredFork R.sevm.benvStat.fork ∧
        taskSlot (Sevm.argWord R.sevm 0) + 1 ≠ 0 ∧
        statusOf (R.devm.getStorVal R.sevm.currentTarget
          (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 9 ∧
        CallReplies R N ∧ Exec.Deriv.ParentPrefix R N ∧
        Ninst.At N.sevm.code N.pc (.exec x) :=
  finalize_pays_appealed_satisfiable

-- BrainChain: Witness.Board.finalize_refunds_poster_exercised
example :
    ∃ R N : Exec.Deriv,
      (R.pc = 0 ∧ R.sevm.code = code ∧ R.devm.stack = [] ∧ R.devm.memory = Mem.empty ∧
        Sevm.selector R.sevm = finalizeSelector ∧ CoveredFork R.sevm.benvStat.fork ∧
        taskSlot (Sevm.argWord R.sevm 0) + 1 ≠ 0 ∧
        (statusOf (R.devm.getStorVal R.sevm.currentTarget
            (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 1 ∨
          statusOf (R.devm.getStorVal R.sevm.currentTarget
            (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 2 ∨
          statusOf (R.devm.getStorVal R.sevm.currentTarget
            (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 3) ∧
        Exec.Deriv.ParentPrefix R N ∧ Ninst.At N.sevm.code N.pc (.exec .call)) ∧
      TransferAt N.devm tokenWord poster.toB256 1000 :=
  finalize_refunds_poster_exercised

-- BrainChain: Witness.Board.finalize_refunds_poster_satisfiable
example :
    ∃ (R N : Exec.Deriv) (x : Xinst),
      R.pc = 0 ∧ R.sevm.code = code ∧ R.devm.stack = [] ∧ R.devm.memory = Mem.empty ∧
        Sevm.selector R.sevm = finalizeSelector ∧ CoveredFork R.sevm.benvStat.fork ∧
        taskSlot (Sevm.argWord R.sevm 0) + 1 ≠ 0 ∧
        (statusOf (R.devm.getStorVal R.sevm.currentTarget
            (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 1 ∨
          statusOf (R.devm.getStorVal R.sevm.currentTarget
            (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 2 ∨
          statusOf (R.devm.getStorVal R.sevm.currentTarget
            (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 3) ∧
        Exec.Deriv.ParentPrefix R N ∧ Ninst.At N.sevm.code N.pc (.exec x) :=
  finalize_refunds_poster_satisfiable

-- BrainChain: Witness.Board.finalize_pays_on_acceptance_exercised
example :
    ∃ R N : Exec.Deriv,
      (R.pc = 0 ∧ R.sevm.code = code ∧ R.devm.stack = [] ∧ R.devm.memory = Mem.empty ∧
        Sevm.selector R.sevm = finalizeSelector ∧ CoveredFork R.sevm.benvStat.fork ∧
        taskSlot (Sevm.argWord R.sevm 0) + 1 ≠ 0 ∧ mapSlot (Sevm.argWord R.sevm 0) 11 ≠ 0 ∧
        AnyStatus (R.devm.getStorVal R.sevm.currentTarget
          (taskSlot (Sevm.argWord R.sevm 0) + 1)) ∧
        CallReplies R N ∧ Exec.Deriv.ParentPrefix R N ∧
        Ninst.At N.sevm.code N.pc (.exec .call)) ∧
      statusOf (R.devm.getStorVal R.sevm.currentTarget
        (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 4 ∧
      acceptedOf (R.devm.getStorVal R.sevm.currentTarget
        (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 1 ∧
      TransferAt N.devm tokenWord payee.toB256 1000 :=
  finalize_pays_on_acceptance_exercised

-- BrainChain: Witness.Board.finalize_pays_on_acceptance_refund_exercised
example :
    ∃ R N : Exec.Deriv,
      (R.pc = 0 ∧ R.sevm.code = code ∧ R.devm.stack = [] ∧ R.devm.memory = Mem.empty ∧
        Sevm.selector R.sevm = finalizeSelector ∧ CoveredFork R.sevm.benvStat.fork ∧
        taskSlot (Sevm.argWord R.sevm 0) + 1 ≠ 0 ∧ mapSlot (Sevm.argWord R.sevm 0) 11 ≠ 0 ∧
        AnyStatus (R.devm.getStorVal R.sevm.currentTarget
          (taskSlot (Sevm.argWord R.sevm 0) + 1)) ∧
        CallReplies R N ∧ Exec.Deriv.ParentPrefix R N ∧
        Ninst.At N.sevm.code N.pc (.exec .call)) ∧
      statusOf (R.devm.getStorVal R.sevm.currentTarget
        (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 1 ∧
      TransferAt N.devm tokenWord poster.toB256 1000 :=
  finalize_pays_on_acceptance_refund_exercised

-- BrainChain: Witness.Board.finalize_pays_on_acceptance_satisfiable
example :
    ∃ (R N : Exec.Deriv) (x : Xinst),
      R.pc = 0 ∧ R.sevm.code = code ∧ R.devm.stack = [] ∧ R.devm.memory = Mem.empty ∧
        Sevm.selector R.sevm = finalizeSelector ∧ CoveredFork R.sevm.benvStat.fork ∧
        taskSlot (Sevm.argWord R.sevm 0) + 1 ≠ 0 ∧ mapSlot (Sevm.argWord R.sevm 0) 11 ≠ 0 ∧
        AnyStatus (R.devm.getStorVal R.sevm.currentTarget
          (taskSlot (Sevm.argWord R.sevm 0) + 1)) ∧
        CallReplies R N ∧ Exec.Deriv.ParentPrefix R N ∧
        Ninst.At N.sevm.code N.pc (.exec x) :=
  finalize_pays_on_acceptance_satisfiable

-- BrainChain: Witness.Board.finalize_never_calls_status6_exercised
example :
    ∃ R : Exec.Deriv,
      (R.pc = 0 ∧ R.sevm.code = code ∧ R.devm.stack = [] ∧ R.devm.memory = Mem.empty ∧
        Sevm.selector R.sevm = finalizeSelector ∧ CoveredFork R.sevm.benvStat.fork ∧
        taskSlot (Sevm.argWord R.sevm 0) + 1 ≠ 0 ∧
        statusOf (R.devm.getStorVal R.sevm.currentTarget
          (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 6) ∧
      ∃ err, R.exn = .error err :=
  finalize_never_calls_status6_exercised

-- BrainChain: Witness.Board.finalize_never_calls_status7_exercised
example :
    ∃ R : Exec.Deriv,
      (R.pc = 0 ∧ R.sevm.code = code ∧ R.devm.stack = [] ∧ R.devm.memory = Mem.empty ∧
        Sevm.selector R.sevm = finalizeSelector ∧ CoveredFork R.sevm.benvStat.fork ∧
        taskSlot (Sevm.argWord R.sevm 0) + 1 ≠ 0 ∧
        statusOf (R.devm.getStorVal R.sevm.currentTarget
          (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 7) ∧
      ∃ err, R.exn = .error err :=
  finalize_never_calls_status7_exercised

-- BrainChain: Witness.Board.finalize_never_calls_status6_satisfiable
example :
    ∃ R N : Exec.Deriv,
      R.pc = 0 ∧ R.sevm.code = code ∧ R.devm.stack = [] ∧ R.devm.memory = Mem.empty ∧
        Sevm.selector R.sevm = finalizeSelector ∧ CoveredFork R.sevm.benvStat.fork ∧
        taskSlot (Sevm.argWord R.sevm 0) + 1 ≠ 0 ∧
        statusOf (R.devm.getStorVal R.sevm.currentTarget
          (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 6 ∧
        Exec.Deriv.ParentPrefix R N :=
  finalize_never_calls_status6_satisfiable

-- BrainChain: Witness.Board.finalize_never_calls_status7_satisfiable
example :
    ∃ R N : Exec.Deriv,
      R.pc = 0 ∧ R.sevm.code = code ∧ R.devm.stack = [] ∧ R.devm.memory = Mem.empty ∧
        Sevm.selector R.sevm = finalizeSelector ∧ CoveredFork R.sevm.benvStat.fork ∧
        taskSlot (Sevm.argWord R.sevm 0) + 1 ≠ 0 ∧
        statusOf (R.devm.getStorVal R.sevm.currentTarget
          (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 7 ∧
        Exec.Deriv.ParentPrefix R N :=
  finalize_never_calls_status7_satisfiable

end Blanc.Lift.BrainChain.Witness.Board


namespace Blanc.Lift.BrainChain.Witness.Board
open Jaune Blanc Blanc.Lift Blanc.Lift.Witness Blanc.Lift.NodeWalk Blanc.Lift.BrainChain.Board
open Blanc.Lift.BrainChain.Witness Blanc.Lift.RunReplies

-- BrainChain: Witness.Board.rule_pays_on_ruling_exercised
example :
    ∃ R N : Exec.Deriv,
      (R.pc = 0 ∧ R.sevm.code = code ∧ R.devm.stack = [] ∧ R.devm.memory = Mem.empty ∧
        Sevm.selector R.sevm = ruleSelector ∧ CoveredFork R.sevm.benvStat.fork ∧
        CallReplies R N ∧ Exec.Deriv.ParentPrefix R N ∧
        Ninst.At N.sevm.code N.pc (.exec .call)) ∧
      statusOf (R.devm.getStorVal R.sevm.currentTarget
        (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 5 ∧
      TransferAt N.devm tokenWord payee.toB256 1000 :=
  rule_pays_on_ruling_exercised

-- BrainChain: Witness.Board.rule_pays_on_ruling_satisfiable
example :
    ∃ (R N : Exec.Deriv) (x : Xinst),
      R.pc = 0 ∧ R.sevm.code = code ∧ R.devm.stack = [] ∧ R.devm.memory = Mem.empty ∧
        Sevm.selector R.sevm = ruleSelector ∧ CoveredFork R.sevm.benvStat.fork ∧
        CallReplies R N ∧ Exec.Deriv.ParentPrefix R N ∧
        Ninst.At N.sevm.code N.pc (.exec x) :=
  rule_pays_on_ruling_satisfiable

-- BrainChain: Witness.Board.ruleAppeal_pays_on_ruling_exercised
example :
    ∃ R N : Exec.Deriv,
      (R.pc = 0 ∧ R.sevm.code = code ∧ R.devm.stack = [] ∧ R.devm.memory = Mem.empty ∧
        Sevm.selector R.sevm = ruleAppealSelector ∧ CoveredFork R.sevm.benvStat.fork ∧
        CallReplies R N ∧ Exec.Deriv.ParentPrefix R N ∧
        Ninst.At N.sevm.code N.pc (.exec .call)) ∧
      statusOf (R.devm.getStorVal R.sevm.currentTarget
        (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 9 ∧
      TransferAt N.devm tokenWord payee.toB256 1000 :=
  ruleAppeal_pays_on_ruling_exercised

-- BrainChain: Witness.Board.ruleAppeal_pays_on_ruling_satisfiable
example :
    ∃ (R N : Exec.Deriv) (x : Xinst),
      R.pc = 0 ∧ R.sevm.code = code ∧ R.devm.stack = [] ∧ R.devm.memory = Mem.empty ∧
        Sevm.selector R.sevm = ruleAppealSelector ∧ CoveredFork R.sevm.benvStat.fork ∧
        CallReplies R N ∧ Exec.Deriv.ParentPrefix R N ∧
        Ninst.At N.sevm.code N.pc (.exec x) :=
  ruleAppeal_pays_on_ruling_satisfiable

end Blanc.Lift.BrainChain.Witness.Board


namespace Blanc.Lift.BrainChain.Witness.Board
open Jaune Blanc Blanc.Lift Blanc.Lift.Witness Blanc.Lift.NodeWalk Blanc.Lift.BrainChain.Board
open Blanc.Lift.BrainChain.Witness

-- BrainChain: Witness.Board.setPaused_requires_guardian_or_owner_exercised
example :
    ∃ (F : Exec.Deriv) (post : Devm),
      (F.pc = 0 ∧ F.sevm.code = code ∧ F.devm.stack = [] ∧ F.devm.memory = Mem.empty ∧
        Sevm.selector F.sevm = setPausedSelector ∧ F.exn = .ok post ∧
        CoveredFork F.sevm.benvStat.fork) ∧
      F.sevm.caller = guardianIn F.sevm F.devm ∧ F.sevm.caller ≠ ownerIn F.sevm F.devm :=
  setPaused_requires_guardian_or_owner_exercised

-- BrainChain: Witness.Board.setPaused_requires_guardian_or_owner_satisfiable
example :
    ∃ (F : Exec.Deriv) (post : Devm),
      F.pc = 0 ∧ F.sevm.code = code ∧ F.devm.stack = [] ∧ F.devm.memory = Mem.empty ∧
        Sevm.selector F.sevm = setPausedSelector ∧ F.exn = .ok post ∧
        CoveredFork F.sevm.benvStat.fork :=
  setPaused_requires_guardian_or_owner_satisfiable

-- BrainChain: Witness.Board.setPaused_by_stranger_reverts
example :
    ∃ F : Exec.Deriv,
      (F.pc = 0 ∧ F.sevm.code = code ∧ F.devm.stack = [] ∧ F.devm.memory = Mem.empty ∧
        Sevm.selector F.sevm = setPausedSelector ∧ CoveredFork F.sevm.benvStat.fork) ∧
      F.sevm.caller ≠ guardianIn F.sevm F.devm ∧ F.sevm.caller ≠ ownerIn F.sevm F.devm ∧
      ∃ e, F.exn = .error e :=
  setPaused_by_stranger_reverts

-- BrainChain: Witness.Board.setGuardian_requires_owner_exercised
example :
    ∃ (F : Exec.Deriv) (post : Devm),
      (F.pc = 0 ∧ F.sevm.code = code ∧ F.devm.stack = [] ∧ F.devm.memory = Mem.empty ∧
        Sevm.selector F.sevm = setGuardianSelector ∧ F.exn = .ok post ∧
        CoveredFork F.sevm.benvStat.fork) ∧
      F.sevm.caller = ownerIn F.sevm F.devm :=
  setGuardian_requires_owner_exercised

-- BrainChain: Witness.Board.setGuardian_requires_owner_satisfiable
example :
    ∃ (F : Exec.Deriv) (post : Devm),
      F.pc = 0 ∧ F.sevm.code = code ∧ F.devm.stack = [] ∧ F.devm.memory = Mem.empty ∧
        Sevm.selector F.sevm = setGuardianSelector ∧ F.exn = .ok post ∧
        CoveredFork F.sevm.benvStat.fork :=
  setGuardian_requires_owner_satisfiable

-- BrainChain: Witness.Board.setOwner_requires_owner_exercised
example :
    ∃ (F : Exec.Deriv) (post : Devm),
      (F.pc = 0 ∧ F.sevm.code = code ∧ F.devm.stack = [] ∧ F.devm.memory = Mem.empty ∧
        Sevm.selector F.sevm = setOwnerSelector ∧ F.exn = .ok post ∧
        CoveredFork F.sevm.benvStat.fork) ∧
      F.sevm.caller = ownerIn F.sevm F.devm :=
  setOwner_requires_owner_exercised

-- BrainChain: Witness.Board.setOwner_requires_owner_satisfiable
example :
    ∃ (F : Exec.Deriv) (post : Devm),
      F.pc = 0 ∧ F.sevm.code = code ∧ F.devm.stack = [] ∧ F.devm.memory = Mem.empty ∧
        Sevm.selector F.sevm = setOwnerSelector ∧ F.exn = .ok post ∧
        CoveredFork F.sevm.benvStat.fork :=
  setOwner_requires_owner_satisfiable

-- BrainChain: Witness.Board.pausedWord_writes_exercised
example :
    ∃ (root node : Exec.Deriv) (write : Exec.StorageWrite),
      (root.pc = 0 ∧ root.sevm.code = code ∧ CoveredFork root.sevm.benvStat.fork ∧
        Exec.Deriv.ParentPrefix root node ∧ Exec.Deriv.successfulSstore? node = some write ∧
        write.key = 5) ∧
      Sevm.selector root.sevm = setPausedSelector :=
  pausedWord_writes_exercised

-- BrainChain: Witness.Board.pausedWord_writes_satisfiable
example :
    ∃ (root node : Exec.Deriv) (write : Exec.StorageWrite),
      root.pc = 0 ∧ root.sevm.code = code ∧ CoveredFork root.sevm.benvStat.fork ∧
        Exec.Deriv.ParentPrefix root node ∧ Exec.Deriv.successfulSstore? node = some write ∧
        write.key = 5 :=
  pausedWord_writes_satisfiable

end Blanc.Lift.BrainChain.Witness.Board


namespace Blanc.Lift.BrainChain.Witness.Board
open Jaune Blanc Blanc.Lift Blanc.Lift.Witness Blanc.Lift.NodeWalk Blanc.Lift.BrainChain.Board
open Blanc.Lift.BrainChain.Witness

-- BrainChain: Witness.Board.safeTransfer_call_exercised
example :
    ∃ (sevm : Sevm) (b : Devm) (M : Mem) (I : Bytes) (G : Nat) (v tw kw ρ p : B256)
      (S : List B256) (T : Conf),
      (Mem.Reads M I ∧ Mem.Wf M ∧ I.sliceD 64 32 0 = p.toBytes ∧ 96 ≤ p.toNat ∧
        p.toNat + 0x200 < 2 ^ 256 ∧
        Reach ShortRun cert.prog sevm ⟨St b (v :: tw :: kw :: ρ :: S) M G, t_36ee_c134, []⟩ T ∧
        AtExec T) ∧
      (∃ f, T.f = .next (.exec .call) f) ∧ TransferAt T.d tokenWord payee.toB256 1000 :=
  safeTransfer_call_exercised

-- BrainChain: Witness.Board.safeTransfer_call_satisfiable
example :
    ∃ (sevm : Sevm) (b : Devm) (M : Mem) (I : Bytes) (G : Nat) (v tw kw ρ p : B256)
      (S : List B256) (T : Conf),
      Mem.Reads M I ∧ Mem.Wf M ∧ I.sliceD 64 32 0 = p.toBytes ∧ 96 ≤ p.toNat ∧
        p.toNat + 0x200 < 2 ^ 256 ∧
        Reach ShortRun cert.prog sevm ⟨St b (v :: tw :: kw :: ρ :: S) M G, t_36ee_c134, []⟩ T ∧
        AtExec T :=
  safeTransfer_call_satisfiable

-- BrainChain: Witness.Board.safeTransfer_returned_exercised
example :
    ∃ (sevm : Sevm) (b : Devm) (M : Mem) (I : Bytes) (G : Nat) (v tw kw ρ p : B256)
      (S : List B256) (D : Devm),
      CoveredFork sevm.benvStat.fork ∧
      (∀ {d d' : Devm}, ShortRun sevm d (.exec .call) d' → d'.returnData.length < 2 ^ 200) ∧
      Mem.Reads M I ∧ Mem.Wf M ∧ I.sliceD 64 32 0 = p.toBytes ∧ 96 ≤ p.toNat ∧
      p.toNat + 2 ^ 201 + 0x200 < 2 ^ 256 ∧
      SFunc.RunP ShortRun cert.prog sevm (St b (v :: tw :: kw :: ρ :: S) M G) t_36ee_c134
        (.returned D) :=
  safeTransfer_returned_exercised

-- BrainChain: Witness.Board.settle_pay_exercised
example :
    ∃ (sevm : Sevm) (b : Devm) (M : Mem) (G : Nat) (a0 pay base id ρ p : B256) (S : List B256)
      (K : List SFunc) (E : List Nat) (T : Conf),
      (CoveredFork sevm.benvStat.fork ∧
        (∀ {d d' : Devm}, ShortRun sevm d (.exec .call) d' → d'.returnData.length < 2 ^ 200) ∧
        (∀ {d d' : Devm}, ShortRun sevm d (.exec .staticcall) d' →
          d'.returnData.length < 2 ^ 200) ∧
        ExecFreeSet cert.prog E = true ∧ (∀ k ∈ [173, 158, 5, 29, 132, 133, 136, 50], k ∈ E) ∧
        (∀ s ∈ K, s.execFreeIn E = true) ∧ PtrInv M p ∧ 96 ≤ p.toNat ∧ p.toNat < 2 ^ 160 ∧
        pay ≠ 0 ∧
        Reach ShortRun cert.prog sevm ⟨St b (a0 :: pay :: base :: id :: ρ :: S) M G, t_2ba4_c107, K⟩
          T ∧
        AtExec T) ∧
      (∃ f, T.f = .next (.exec .call) f) ∧ TransferAt T.d tokenWord payee.toB256 1000 :=
  settle_pay_exercised

-- BrainChain: Witness.Board.settle_pay_satisfiable
example :
    ∃ (sevm : Sevm) (b : Devm) (M : Mem) (G : Nat) (a0 pay base id ρ p : B256) (S : List B256)
      (K : List SFunc) (E : List Nat) (T : Conf),
      CoveredFork sevm.benvStat.fork ∧
        (∀ {d d' : Devm}, ShortRun sevm d (.exec .call) d' → d'.returnData.length < 2 ^ 200) ∧
        (∀ {d d' : Devm}, ShortRun sevm d (.exec .staticcall) d' →
          d'.returnData.length < 2 ^ 200) ∧
        ExecFreeSet cert.prog E = true ∧ (∀ k ∈ [173, 158, 5, 29, 132, 133, 136, 50], k ∈ E) ∧
        (∀ s ∈ K, s.execFreeIn E = true) ∧ PtrInv M p ∧ 96 ≤ p.toNat ∧ p.toNat < 2 ^ 160 ∧
        pay ≠ 0 ∧
        Reach ShortRun cert.prog sevm ⟨St b (a0 :: pay :: base :: id :: ρ :: S) M G, t_2ba4_c107, K⟩
          T ∧
        AtExec T :=
  settle_pay_satisfiable

-- BrainChain: Witness.Board.settle_refund_exercised
example :
    ∃ (sevm : Sevm) (b : Devm) (M : Mem) (G : Nat) (a0 base id ρ p : B256) (S : List B256)
      (K : List SFunc) (E : List Nat) (T : Conf),
      (CoveredFork sevm.benvStat.fork ∧ ExecFreeSet cert.prog E = true ∧
        (∀ k ∈ [135, 173, 158, 5, 29], k ∈ E) ∧ (∀ s ∈ K, s.execFreeIn E = true) ∧
        PtrInv M p ∧ 96 ≤ p.toNat ∧ p.toNat < 2 ^ 160 ∧
        Reach ShortRun cert.prog sevm ⟨St b (a0 :: 0 :: base :: id :: ρ :: S) M G, t_2ba4_c107, K⟩ T ∧
        AtExec T) ∧
      (∃ f, T.f = .next (.exec .call) f) ∧ TransferAt T.d tokenWord poster.toB256 1000 :=
  settle_refund_exercised

-- BrainChain: Witness.Board.settle_refund_satisfiable
example :
    ∃ (sevm : Sevm) (b : Devm) (M : Mem) (G : Nat) (a0 base id ρ p : B256) (S : List B256)
      (K : List SFunc) (E : List Nat) (T : Conf),
      CoveredFork sevm.benvStat.fork ∧ ExecFreeSet cert.prog E = true ∧
        (∀ k ∈ [135, 173, 158, 5, 29], k ∈ E) ∧ (∀ s ∈ K, s.execFreeIn E = true) ∧
        PtrInv M p ∧ 96 ≤ p.toNat ∧ p.toNat < 2 ^ 160 ∧
        Reach ShortRun cert.prog sevm ⟨St b (a0 :: 0 :: base :: id :: ρ :: S) M G, t_2ba4_c107, K⟩ T ∧
        AtExec T :=
  settle_refund_satisfiable

-- BrainChain: Witness.Board.bond114_call_exercised
example :
    ∃ (sevm : Sevm) (b : Devm) (M : Mem) (G : Nat) (S : List B256) (T : Conf) (a base id ρ q : B256),
      (CoveredFork sevm.benvStat.fork ∧ PtrInv M q ∧ 96 ≤ q.toNat ∧ q.toNat + 0x200 < 2 ^ 256 ∧
        Reach ShortRun cert.prog sevm ⟨St b (0 :: a :: base :: id :: ρ :: S) M G, t_2f85_c114, []⟩
          T ∧
        AtExec T) ∧
      (∃ f, T.f = .next (.exec .call) f) ∧ TransferAt T.d tokenWord appellant.toB256 100 :=
  bond114_call_exercised

-- BrainChain: Witness.Board.bond114_call_satisfiable
example :
    ∃ (sevm : Sevm) (b : Devm) (M : Mem) (G : Nat) (S : List B256) (T : Conf) (a base id ρ q : B256),
      CoveredFork sevm.benvStat.fork ∧ PtrInv M q ∧ 96 ≤ q.toNat ∧ q.toNat + 0x200 < 2 ^ 256 ∧
        Reach ShortRun cert.prog sevm ⟨St b (0 :: a :: base :: id :: ρ :: S) M G, t_2f85_c114, []⟩
          T ∧
        AtExec T :=
  bond114_call_satisfiable

-- BrainChain: Witness.Board.bond114_gen_call_satisfiable
example :
    ∃ (sevm : Sevm) (b : Devm) (M : Mem) (G : Nat) (S : List B256) (T : Conf)
      (x a base id ρ q : B256),
      CoveredFork sevm.benvStat.fork ∧ PtrInv M q ∧ 96 ≤ q.toNat ∧ q.toNat + 0x200 < 2 ^ 256 ∧
        Reach ShortRun cert.prog sevm ⟨St b (x :: a :: base :: id :: ρ :: S) M G, t_2f85_c114, []⟩
          T ∧
        AtExec T :=
  bond114_gen_call_satisfiable

-- BrainChain: Witness.Board.bond114_gen_returned_exercised
example :
    ∃ (sevm : Sevm) (b : Devm) (M : Mem) (G : Nat) (S : List B256) (x a base id ρ q : B256)
      (D : Devm),
      CoveredFork sevm.benvStat.fork ∧
      (∀ {d d' : Devm}, ShortRun sevm d (.exec .call) d' → d'.returnData.length < 2 ^ 200) ∧
      PtrInv M q ∧ 96 ≤ q.toNat ∧ q.toNat + 2 ^ 201 + 0x200 < 2 ^ 256 ∧
      SFunc.RunP ShortRun cert.prog sevm (St b (x :: a :: base :: id :: ρ :: S) M G) t_2f85_c114
        (.returned D) :=
  bond114_gen_returned_exercised

-- BrainChain: Witness.Board.req148_inside_exercised
example :
    ∃ (sevm : Sevm) (d : Devm) (T : Conf),
      (Reach ShortRun cert.prog sevm ⟨d, t_307c_c148, []⟩ T ∧ AtExec T) ∧
        ∃ f, T.f = .next (.exec .staticcall) f :=
  req148_inside_exercised

-- BrainChain: Witness.Board.req148_inside_satisfiable
example :
    ∃ (sevm : Sevm) (d : Devm) (T : Conf),
      Reach ShortRun cert.prog sevm ⟨d, t_307c_c148, []⟩ T ∧ AtExec T :=
  req148_inside_satisfiable

-- BrainChain: Witness.Board.req148_returned_exercised
example :
    ∃ (sevm : Sevm) (b : Devm) (M : Mem) (G : Nat) (S : List B256) (D : Devm)
      (x0 x1 x2 x3 ρ p : B256),
      CoveredFork sevm.benvStat.fork ∧
      (∀ {d d' : Devm}, ShortRun sevm d (.exec .staticcall) d' →
        d'.returnData.length < 2 ^ 200) ∧
      PtrInv M p ∧ 96 ≤ p.toNat ∧ p.toNat < 2 ^ 239 ∧
      SFunc.RunP ShortRun cert.prog sevm (St b (x0 :: x1 :: x2 :: x3 :: ρ :: S) M G) t_307c_c148
        (.returned D) :=
  req148_returned_exercised

end Blanc.Lift.BrainChain.Witness.Board


namespace Blanc.Lift.BrainChain.Witness.Gate
open Jaune Blanc Blanc.Lift Blanc.Lift.Witness Blanc.Lift.NodeWalk Blanc.Lift.BrainChain.Gate
open Blanc.Lift.BrainChain.Witness

-- BrainChain: Witness.Gate.setPaused_requires_safe_or_watcher_exercised
example :
    ∃ (F : Exec.Deriv) (post : Devm),
      (F.pc = 0 ∧ F.sevm.code = code ∧ F.devm.stack = [] ∧ F.devm.memory = Mem.empty ∧
        Sevm.selector F.sevm = setPausedSelector ∧ F.exn = .ok post ∧
        CoveredFork F.sevm.benvStat.fork) ∧
      F.sevm.caller ≠ safe ∧ Sevm.argWord F.sevm 0 ≠ 0 ∧ F.sevm.caller = watcherIn F.sevm F.devm :=
  setPaused_requires_safe_or_watcher_exercised

-- BrainChain: Witness.Gate.setPaused_requires_safe_or_watcher_satisfiable
example :
    ∃ (F : Exec.Deriv) (post : Devm),
      F.pc = 0 ∧ F.sevm.code = code ∧ F.devm.stack = [] ∧ F.devm.memory = Mem.empty ∧
        Sevm.selector F.sevm = setPausedSelector ∧ F.exn = .ok post ∧
        CoveredFork F.sevm.benvStat.fork :=
  setPaused_requires_safe_or_watcher_satisfiable

-- BrainChain: Witness.Gate.unpause_requires_safe_exercised
example :
    ∃ (F : Exec.Deriv) (post : Devm),
      (F.pc = 0 ∧ F.sevm.code = code ∧ F.devm.stack = [] ∧ F.devm.memory = Mem.empty ∧
        Sevm.selector F.sevm = setPausedSelector ∧ Sevm.argWord F.sevm 0 = 0 ∧
        F.exn = .ok post ∧ CoveredFork F.sevm.benvStat.fork) ∧
      F.sevm.caller = safe :=
  unpause_requires_safe_exercised

-- BrainChain: Witness.Gate.unpause_requires_safe_satisfiable
example :
    ∃ (F : Exec.Deriv) (post : Devm),
      F.pc = 0 ∧ F.sevm.code = code ∧ F.devm.stack = [] ∧ F.devm.memory = Mem.empty ∧
        Sevm.selector F.sevm = setPausedSelector ∧ Sevm.argWord F.sevm 0 = 0 ∧
        F.exn = .ok post ∧ CoveredFork F.sevm.benvStat.fork :=
  unpause_requires_safe_satisfiable

-- BrainChain: Witness.Gate.unpause_by_watcher_reverts
example :
    ∃ F : Exec.Deriv,
      (F.pc = 0 ∧ F.sevm.code = code ∧ F.devm.stack = [] ∧ F.devm.memory = Mem.empty ∧
        Sevm.selector F.sevm = setPausedSelector ∧ Sevm.argWord F.sevm 0 = 0 ∧
        CoveredFork F.sevm.benvStat.fork) ∧
      F.sevm.caller = watcherIn F.sevm F.devm ∧ F.sevm.caller ≠ safe ∧ ∃ e, F.exn = .error e :=
  unpause_by_watcher_reverts

-- BrainChain: Witness.Gate.veto_requires_safe_or_watcher_exercised
example :
    ∃ (F : Exec.Deriv) (post : Devm),
      (F.pc = 0 ∧ F.sevm.code = code ∧ F.devm.stack = [] ∧ F.devm.memory = Mem.empty ∧
        Sevm.selector F.sevm = vetoSelector ∧ F.exn = .ok post ∧
        CoveredFork F.sevm.benvStat.fork) ∧
      F.sevm.caller ≠ safe ∧ F.sevm.caller = watcherIn F.sevm F.devm :=
  veto_requires_safe_or_watcher_exercised

-- BrainChain: Witness.Gate.veto_requires_safe_or_watcher_safe_exercised
example :
    ∃ (F : Exec.Deriv) (post : Devm),
      (F.pc = 0 ∧ F.sevm.code = code ∧ F.devm.stack = [] ∧ F.devm.memory = Mem.empty ∧
        Sevm.selector F.sevm = vetoSelector ∧ F.exn = .ok post ∧
        CoveredFork F.sevm.benvStat.fork) ∧
      F.sevm.caller = safe :=
  veto_requires_safe_or_watcher_safe_exercised

-- BrainChain: Witness.Gate.veto_requires_safe_or_watcher_satisfiable
example :
    ∃ (F : Exec.Deriv) (post : Devm),
      F.pc = 0 ∧ F.sevm.code = code ∧ F.devm.stack = [] ∧ F.devm.memory = Mem.empty ∧
        Sevm.selector F.sevm = vetoSelector ∧ F.exn = .ok post ∧
        CoveredFork F.sevm.benvStat.fork :=
  veto_requires_safe_or_watcher_satisfiable

-- BrainChain: Witness.Gate.setWatcher_requires_safe_exercised
example :
    ∃ (F : Exec.Deriv) (post : Devm),
      (F.pc = 0 ∧ F.sevm.code = code ∧ F.devm.stack = [] ∧ F.devm.memory = Mem.empty ∧
        Sevm.selector F.sevm = setWatcherSelector ∧ F.exn = .ok post ∧
        CoveredFork F.sevm.benvStat.fork) ∧
      F.sevm.caller = safe :=
  setWatcher_requires_safe_exercised

-- BrainChain: Witness.Gate.setWatcher_requires_safe_satisfiable
example :
    ∃ (F : Exec.Deriv) (post : Devm),
      F.pc = 0 ∧ F.sevm.code = code ∧ F.devm.stack = [] ∧ F.devm.memory = Mem.empty ∧
        Sevm.selector F.sevm = setWatcherSelector ∧ F.exn = .ok post ∧
        CoveredFork F.sevm.benvStat.fork :=
  setWatcher_requires_safe_satisfiable

-- BrainChain: Witness.Gate.storage_writes_exercised
example :
    ∃ (root node : Exec.Deriv) (write : Exec.StorageWrite),
      (root.pc = 0 ∧ root.sevm.code = code ∧ CoveredFork root.sevm.benvStat.fork ∧
        Exec.Deriv.ParentPrefix root node ∧ Exec.Deriv.successfulSstore? node = some write) ∧
      write.key = 0 ∧ write.value = 0x55 ∧ root.sevm.caller = safe :=
  storage_writes_exercised

-- BrainChain: Witness.Gate.storage_writes_satisfiable
example :
    ∃ (root node : Exec.Deriv) (write : Exec.StorageWrite),
      root.pc = 0 ∧ root.sevm.code = code ∧ CoveredFork root.sevm.benvStat.fork ∧
        Exec.Deriv.ParentPrefix root node ∧ Exec.Deriv.successfulSstore? node = some write :=
  storage_writes_satisfiable

end Blanc.Lift.BrainChain.Witness.Gate


namespace Blanc.Lift.BrainChain.Witness.Executor
open Jaune Blanc Blanc.Lift Blanc.Lift.Witness Blanc.Lift.NodeWalk Blanc.Lift.BrainChain.Executor
open Blanc.Lift.BrainChain.Witness

-- BrainChain: Witness.Executor.veto_requires_guardian_exercised
example :
    ∃ (F : Exec.Deriv) (post : Devm),
      (F.pc = 0 ∧ F.sevm.code = code ∧ F.devm.stack = [] ∧ F.devm.memory = Mem.empty ∧
        Sevm.selector F.sevm = vetoSelector ∧ F.exn = .ok post ∧
        CoveredFork F.sevm.benvStat.fork) ∧
      F.sevm.caller = guardianIn F.sevm F.devm :=
  veto_requires_guardian_exercised

-- BrainChain: Witness.Executor.veto_requires_guardian_satisfiable
example :
    ∃ (F : Exec.Deriv) (post : Devm),
      F.pc = 0 ∧ F.sevm.code = code ∧ F.devm.stack = [] ∧ F.devm.memory = Mem.empty ∧
        Sevm.selector F.sevm = vetoSelector ∧ F.exn = .ok post ∧
        CoveredFork F.sevm.benvStat.fork :=
  veto_requires_guardian_satisfiable

-- BrainChain: Witness.Executor.clearVeto_requires_admin_exercised
example :
    ∃ (F : Exec.Deriv) (post : Devm),
      (F.pc = 0 ∧ F.sevm.code = code ∧ F.devm.stack = [] ∧ F.devm.memory = Mem.empty ∧
        Sevm.selector F.sevm = clearVetoSelector ∧ F.exn = .ok post ∧
        CoveredFork F.sevm.benvStat.fork) ∧
      F.sevm.caller = keeper ∧ F.sevm.caller ≠ guardianIn F.sevm F.devm :=
  clearVeto_requires_admin_exercised

-- BrainChain: Witness.Executor.clearVeto_requires_admin_satisfiable
example :
    ∃ (F : Exec.Deriv) (post : Devm),
      F.pc = 0 ∧ F.sevm.code = code ∧ F.devm.stack = [] ∧ F.devm.memory = Mem.empty ∧
        Sevm.selector F.sevm = clearVetoSelector ∧ F.exn = .ok post ∧
        CoveredFork F.sevm.benvStat.fork :=
  clearVeto_requires_admin_satisfiable

-- BrainChain: Witness.Executor.setGuardian_requires_admin_exercised
example :
    ∃ (F : Exec.Deriv) (post : Devm),
      (F.pc = 0 ∧ F.sevm.code = code ∧ F.devm.stack = [] ∧ F.devm.memory = Mem.empty ∧
        Sevm.selector F.sevm = setGuardianSelector ∧ F.exn = .ok post ∧
        CoveredFork F.sevm.benvStat.fork) ∧
      F.sevm.caller = keeper ∧ F.sevm.caller ≠ guardianIn F.sevm F.devm :=
  setGuardian_requires_admin_exercised

-- BrainChain: Witness.Executor.setGuardian_requires_admin_satisfiable
example :
    ∃ (F : Exec.Deriv) (post : Devm),
      F.pc = 0 ∧ F.sevm.code = code ∧ F.devm.stack = [] ∧ F.devm.memory = Mem.empty ∧
        Sevm.selector F.sevm = setGuardianSelector ∧ F.exn = .ok post ∧
        CoveredFork F.sevm.benvStat.fork :=
  setGuardian_requires_admin_satisfiable

-- BrainChain: Witness.Executor.execute_requires_open_change_exercised
example :
    ∃ (F : Exec.Deriv) (post : Devm),
      F.pc = 0 ∧ F.sevm.code = code ∧ F.devm.stack = [] ∧ F.devm.memory = Mem.empty ∧
        Sevm.selector F.sevm = executeSelector ∧ F.exn = .ok post ∧
        CoveredFork F.sevm.benvStat.fork ∧ changeSlot (Sevm.argWord F.sevm 0) + 2 ≠ 0 :=
  execute_requires_open_change_exercised

-- BrainChain: Witness.Executor.execute_requires_open_change_satisfiable
example :
    ∃ (F : Exec.Deriv) (post : Devm),
      F.pc = 0 ∧ F.sevm.code = code ∧ F.devm.stack = [] ∧ F.devm.memory = Mem.empty ∧
        Sevm.selector F.sevm = executeSelector ∧ F.exn = .ok post ∧
        CoveredFork F.sevm.benvStat.fork ∧ changeSlot (Sevm.argWord F.sevm 0) + 2 ≠ 0 :=
  execute_requires_open_change_satisfiable

-- BrainChain: Witness.Executor.execute_marks_before_call_exercised
example :
    ∃ (R N : Exec.Deriv),
      R.pc = 0 ∧ R.sevm.code = code ∧ R.devm.stack = [] ∧ R.devm.memory = Mem.empty ∧
        Sevm.selector R.sevm = executeSelector ∧ CoveredFork R.sevm.benvStat.fork ∧
        changeSlot (Sevm.argWord R.sevm 0) + 2 ≠ 0 ∧ Exec.Deriv.ParentPrefix R N ∧
        Ninst.At N.sevm.code N.pc (.exec .call) :=
  execute_marks_before_call_exercised

-- BrainChain: Witness.Executor.execute_marks_before_call_satisfiable
example :
    ∃ (R N : Exec.Deriv) (x : Xinst),
      R.pc = 0 ∧ R.sevm.code = code ∧ R.devm.stack = [] ∧ R.devm.memory = Mem.empty ∧
        Sevm.selector R.sevm = executeSelector ∧ CoveredFork R.sevm.benvStat.fork ∧
        changeSlot (Sevm.argWord R.sevm 0) + 2 ≠ 0 ∧ Exec.Deriv.ParentPrefix R N ∧
        Ninst.At N.sevm.code N.pc (.exec x) :=
  execute_marks_before_call_satisfiable

end Blanc.Lift.BrainChain.Witness.Executor
