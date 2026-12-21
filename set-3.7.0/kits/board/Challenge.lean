import Blanc.Lift.BrainChain.V370.Board.Writes
import Blanc.Lift.BrainChain.V370.Board.Transfer
import Blanc.Lift.BrainChain.V370.Board.Finalize
import Blanc.Lift.BrainChain.V370.Board.PaySettle
import Blanc.Lift.BrainChain.V370.Board.FinalizePay
import Blanc.Lift.BrainChain.V370.Board.FinalizeRuled
import Blanc.Lift.BrainChain.V370.Board.FinalizeAppealed
import Blanc.Lift.BrainChain.V370.Board.FinalizeAll
import Blanc.Lift.BrainChain.V370.Board.Ruling
import Blanc.Lift.BrainChain.V370.Board.RuleWalk
import Blanc.Lift.BrainChain.V370.Board.RulePays
import Blanc.Lift.BrainChain.V370.Board.AppealWalk
import Blanc.Lift.BrainChain.V370.Board.AppealPays
import Blanc.Lift.BrainChain.V370.Board.RulePaysLog
import Blanc.Lift.BrainChain.V370.Board.AppealLog
import Blanc.Lift.BrainChain.V370.Board.Admin
import Blanc.Lift.BrainChain.V370.Board.VerdictGrade
import Blanc.Lift.BrainChain.V370.Board.VerdictWorker
import Blanc.Lift.BrainChain.V370.Board.VerdictRule

/-!
# TaskBoard of BrainChain contract set 3.7.0

The statements of the TaskBoard kit, about the deployed runtime at `0xD20f72a752FbDb136111e5c443e0ED4F94471b49` on BrainChain testnet
(chain 274630), certified as `Blanc.Lift.BrainChain.V370.Board.code` by the model this kit pins. Each statement is
pinned in `set-3.7.0/lean/Claims.lean` of usebrainchain/brainchain-contract-proofs and proved there;
`setPaused_requires_guardian_or_owner` is the reference. A task names one theorem of this file.
-/

namespace BrainChainKit.Board

open Jaune Blanc Blanc.Lift Blanc.Lift.WriteSite Blanc.Lift.BrainChain Blanc.Lift.BrainChain.V370.Board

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

theorem pausedWord_writes_posts {root node : Exec.Deriv} (pc : root.pc = 0)
    (onCode : root.sevm.code = code) (fork : CoveredFork root.sevm.benvStat.fork)
    (chain : Exec.Deriv.ParentPrefix root node)
    {write : Exec.StorageWrite} (found : Exec.Deriv.successfulSstore? node = some write)
    (slot : write.key = 5) :
    Sevm.selector root.sevm = setPausedSelector ∨ Sevm.selector root.sevm = setGuardianSelector ∨
      Sevm.selector root.sevm = postSelector ∨
      Sevm.selector root.sevm = postRuleGradedSelector ∨ HashSlot root.sevm 5 := sorry

theorem verdictSignerWord_writes {root node : Exec.Deriv} (pc : root.pc = 0)
    (onCode : root.sevm.code = code) (fork : CoveredFork root.sevm.benvStat.fork)
    (chain : Exec.Deriv.ParentPrefix root node)
    {write : Exec.StorageWrite} (found : Exec.Deriv.successfulSstore? node = some write)
    (slot : write.key = 15) :
    Sevm.selector root.sevm = setVerdictSignerSelector ∨ Sevm.selector root.sevm = postSelector ∨
      Sevm.selector root.sevm = postRuleGradedSelector ∨ HashSlot root.sevm 15 := sorry

theorem setVerdictSigner_requires_admin {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = setVerdictSignerSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :
    ∃ out : Bytes, StaticAnswered F.sevm F.devm decisions ownerData out ∧ 32 ≤ out.length ∧
      Bytes.toB256 (out.take 32) = F.sevm.caller.toB256 := sorry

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

theorem proveVerdict_requires_signer {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = proveVerdictSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork)
    (hrepS : ∀ {d d' : Devm}, Ninst.Run F.sevm d (.exec .staticcall) d' →
      d'.returnData.length < 2 ^ 200) :
    statementHashWord F.sevm F.devm (Sevm.argWord F.sevm 0) ≠ 0 ∧
      ∃ (b : Devm) (input out : Bytes), StaticAnswered F.sevm b ecrecoverAdr input out ∧
        input.length = 128 ∧ (answerWord out).toAdr = verdictSignerIn F.sevm F.devm ∧
        verdictSignerIn F.sevm F.devm ≠ 0 := sorry

theorem gradeWithVerdict_requires_signer {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = gradeWithVerdictSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork)
    (hrepS : ∀ {d d' : Devm}, Ninst.Run F.sevm d (.exec .staticcall) d' →
      d'.returnData.length < 2 ^ 200)
    (apart : recordSlot (Sevm.argWord F.sevm 0) + 10 ≠ 0) :
    statementHashWord F.sevm F.devm (Sevm.argWord F.sevm 0) ≠ 0 ∧
      ∃ (b : Devm) (input out : Bytes), StaticAnswered F.sevm b ecrecoverAdr input out ∧
        input.length = 128 ∧ (answerWord out).toAdr = verdictSignerIn F.sevm F.devm ∧
        verdictSignerIn F.sevm F.devm ≠ 0 := sorry

theorem grade_accepts_only_verified {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = gradeSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork)
    (apart1 : recordSlot (Sevm.argWord F.sevm 0) + 1 ≠ 0)
    (apart10 : recordSlot (Sevm.argWord F.sevm 0) + 10 ≠ 0)
    (apart11 : recordSlot (Sevm.argWord F.sevm 0) + 11 ≠ 0)
    (used10 : usedSlot (Sevm.argWord F.sevm 1) ≠ recordSlot (Sevm.argWord F.sevm 0) + 10)
    (used11 : usedSlot (Sevm.argWord F.sevm 1) ≠ recordSlot (Sevm.argWord F.sevm 0) + 11) :
    acceptedByteOf
        (post.getStorVal F.sevm.currentTarget (recordSlot (Sevm.argWord F.sevm 0) + 1)) ≠ 0 →
      statementHashWord F.sevm F.devm (Sevm.argWord F.sevm 0) ≠ 0 →
      verifiedOf
        (F.devm.getStorVal F.sevm.currentTarget (recordSlot (Sevm.argWord F.sevm 0) + 11)) ≠ 0 := sorry

theorem proveVerdict_signed_accepting {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = proveVerdictSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork)
    (hrepS : ∀ {d d' : Devm}, Ninst.Run F.sevm d (.exec .staticcall) d' →
      d'.returnData.length < 2 ^ 200) :
    statementHashWord F.sevm F.devm (Sevm.argWord F.sevm 0) ≠ 0 ∧
      ∃ (b : Devm) (input out : Bytes) (worker : Adr),
        StaticAnswered F.sevm b ecrecoverAdr input out ∧ input.length = 128 ∧
        input.sliceD 0 32 0 = (acceptingVerdictDigest F.sevm (Sevm.argWord F.sevm 0) worker
          (resultHashWord F.sevm F.devm (Sevm.argWord F.sevm 0))
          (statementHashWord F.sevm F.devm (Sevm.argWord F.sevm 0))).toBytes ∧
        (answerWord out).toAdr = verdictSignerIn F.sevm F.devm ∧
        verdictSignerIn F.sevm F.devm ≠ 0 := sorry

theorem gradeWithVerdict_signed_accepting {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = gradeWithVerdictSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork)
    (hrepS : ∀ {d d' : Devm}, Ninst.Run F.sevm d (.exec .staticcall) d' →
      d'.returnData.length < 2 ^ 200)
    (apart4 : recordSlot (Sevm.argWord F.sevm 0) + 4 ≠ 0)
    (apart10 : recordSlot (Sevm.argWord F.sevm 0) + 10 ≠ 0) :
    statementHashWord F.sevm F.devm (Sevm.argWord F.sevm 0) ≠ 0 ∧
      ∃ (b : Devm) (input out : Bytes) (worker : Adr),
        StaticAnswered F.sevm b ecrecoverAdr input out ∧ input.length = 128 ∧
        input.sliceD 0 32 0 = (acceptingVerdictDigest F.sevm (Sevm.argWord F.sevm 0) worker
          (resultHashWord F.sevm F.devm (Sevm.argWord F.sevm 0))
          (statementHashWord F.sevm F.devm (Sevm.argWord F.sevm 0))).toBytes ∧
        (answerWord out).toAdr = verdictSignerIn F.sevm F.devm ∧
        verdictSignerIn F.sevm F.devm ≠ 0 := sorry

theorem proveVerdict_signed_worker {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = proveVerdictSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork)
    (hrepS : ∀ {d d' : Devm}, Ninst.Run F.sevm d (.exec .staticcall) d' →
      d'.returnData.length < 2 ^ 200) :
    statementHashWord F.sevm F.devm (Sevm.argWord F.sevm 0) ≠ 0 ∧
      ∃ (b : Devm) (input out : Bytes) (worker : Adr),
        StaticAnswered F.sevm b ecrecoverAdr input out ∧ input.length = 128 ∧
        input.sliceD 0 32 0 = (acceptingVerdictDigest F.sevm (Sevm.argWord F.sevm 0) worker
          (resultHashWord F.sevm F.devm (Sevm.argWord F.sevm 0))
          (statementHashWord F.sevm F.devm (Sevm.argWord F.sevm 0))).toBytes ∧
        (answerWord out).toAdr = verdictSignerIn F.sevm F.devm ∧
        verdictSignerIn F.sevm F.devm ≠ 0 ∧
        (workerIdWord F.sevm F.devm (Sevm.argWord F.sevm 0) >>> 160 = 0 →
          workerIdWord F.sevm F.devm (Sevm.argWord F.sevm 0) ≠ 0 →
          worker = (workerIdWord F.sevm F.devm (Sevm.argWord F.sevm 0)).toAdr) := sorry

theorem gradeWithVerdict_signed_worker {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = gradeWithVerdictSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork)
    (hrepS : ∀ {d d' : Devm}, Ninst.Run F.sevm d (.exec .staticcall) d' →
      d'.returnData.length < 2 ^ 200)
    (apart2 : recordSlot (Sevm.argWord F.sevm 0) + 2 ≠ 0)
    (apart4 : recordSlot (Sevm.argWord F.sevm 0) + 4 ≠ 0)
    (apart10 : recordSlot (Sevm.argWord F.sevm 0) + 10 ≠ 0) :
    statementHashWord F.sevm F.devm (Sevm.argWord F.sevm 0) ≠ 0 ∧
      ∃ (b : Devm) (input out : Bytes) (worker : Adr),
        StaticAnswered F.sevm b ecrecoverAdr input out ∧ input.length = 128 ∧
        input.sliceD 0 32 0 = (acceptingVerdictDigest F.sevm (Sevm.argWord F.sevm 0) worker
          (resultHashWord F.sevm F.devm (Sevm.argWord F.sevm 0))
          (statementHashWord F.sevm F.devm (Sevm.argWord F.sevm 0))).toBytes ∧
        (answerWord out).toAdr = verdictSignerIn F.sevm F.devm ∧
        verdictSignerIn F.sevm F.devm ≠ 0 ∧
        (workerIdWord F.sevm F.devm (Sevm.argWord F.sevm 0) >>> 160 = 0 →
          workerIdWord F.sevm F.devm (Sevm.argWord F.sevm 0) ≠ 0 →
          worker = (workerIdWord F.sevm F.devm (Sevm.argWord F.sevm 0)).toAdr) := sorry

theorem rule_pays_only_verified {R N : Exec.Deriv}
    (pc : R.pc = 0) (onCode : R.sevm.code = code)
    (stack : R.devm.stack = []) (memory : R.devm.memory = Mem.empty)
    (selector : Sevm.selector R.sevm = ruleSelector)
    (fork : CoveredFork R.sevm.benvStat.fork)
    (hrep : ∀ {d d' : Devm}, Ninst.Run R.sevm d (.exec .call) d' → d'.returnData.length < 2 ^ 200)
    (hrepS : ∀ {d d' : Devm}, Ninst.Run R.sevm d (.exec .staticcall) d' → d'.returnData.length < 2 ^ 200)
    (apart10 : recordSlot (Sevm.argWord R.sevm 0) + 10 ≠ 0)
    (apart11 : recordSlot (Sevm.argWord R.sevm 0) + 11 ≠ 0)
    (used10 : usedSlot (Sevm.argWord R.sevm 1) ≠ recordSlot (Sevm.argWord R.sevm 0) + 10)
    (used11 : usedSlot (Sevm.argWord R.sevm 1) ≠ recordSlot (Sevm.argWord R.sevm 0) + 11)
    (chain : Exec.Deriv.ParentPrefix R N) {x : Xinst}
    (external : Ninst.At N.sevm.code N.pc (.exec x)) :
    x = .call → ∃ (d3 d4 : Devm) (pay : B256),
      (pay = acceptedOf (d3.getStorVal R.sevm.currentTarget
          (taskSlot (Sevm.argWord R.sevm 0) + 1)) ∨ pay = 0 ∨ pay = 1) ∧
      PayOutcome R.sevm N.devm (taskSlot (Sevm.argWord R.sevm 0)) pay
        (d4.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1)) ∧
      (pay ≠ 0 → statementHashWord R.sevm R.devm (Sevm.argWord R.sevm 0) ≠ 0 →
        verifiedOf (R.devm.getStorVal R.sevm.currentTarget
          (recordSlot (Sevm.argWord R.sevm 0) + 11)) ≠ 0) := sorry

theorem ruleAppeal_pays_only_verified {R N : Exec.Deriv}
    (pc : R.pc = 0) (onCode : R.sevm.code = code)
    (stack : R.devm.stack = []) (memory : R.devm.memory = Mem.empty)
    (selector : Sevm.selector R.sevm = ruleAppealSelector)
    (fork : CoveredFork R.sevm.benvStat.fork)
    (hrep : ∀ {d d' : Devm}, Ninst.Run R.sevm d (.exec .call) d' → d'.returnData.length < 2 ^ 200)
    (hrepS : ∀ {d d' : Devm}, Ninst.Run R.sevm d (.exec .staticcall) d' → d'.returnData.length < 2 ^ 200)
    (apart10 : recordSlot (Sevm.argWord R.sevm 0) + 10 ≠ 0)
    (apart11 : recordSlot (Sevm.argWord R.sevm 0) + 11 ≠ 0)
    (used10 : usedSlot (Sevm.argWord R.sevm 1) ≠ recordSlot (Sevm.argWord R.sevm 0) + 10)
    (used11 : usedSlot (Sevm.argWord R.sevm 1) ≠ recordSlot (Sevm.argWord R.sevm 0) + 11)
    (chain : Exec.Deriv.ParentPrefix R N) {x : Xinst}
    (external : Ninst.At N.sevm.code N.pc (.exec x)) :
    x = .call →
      (∃ b' : Devm, BondOutcome R.sevm b' N.devm (taskSlot (Sevm.argWord R.sevm 0))
        (mapSlot (Sevm.argWord R.sevm 0) 12)) ∨
      ∃ (d3 d4 : Devm) (pay : B256),
        (pay = ruledOf (d3.getStorVal R.sevm.currentTarget (mapSlot (Sevm.argWord R.sevm 0) 12)) ∨
          pay = 0 ∨ pay = 1) ∧
        PayOutcome R.sevm N.devm (taskSlot (Sevm.argWord R.sevm 0)) pay
          (d4.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1)) ∧
        (pay ≠ 0 → statementHashWord R.sevm R.devm (Sevm.argWord R.sevm 0) ≠ 0 →
          verifiedOf (R.devm.getStorVal R.sevm.currentTarget
            (recordSlot (Sevm.argWord R.sevm 0) + 11)) ≠ 0) := sorry

end BrainChainKit.Board
