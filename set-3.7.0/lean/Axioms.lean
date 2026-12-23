import Blanc.Lift.BrainChain.V370.Gate.Writes
import Blanc.Lift.BrainChain.V370.Board.Writes
import Blanc.Lift.BrainChain.V370.Executor.Marks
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
import Blanc.Lift.BrainChain.V370.Board.RulingLog
import Blanc.Lift.BrainChain.V370.Board.RulePaysLog
import Blanc.Lift.BrainChain.V370.Board.AppealLog
import Blanc.Lift.BrainChain.Log.Writes
import Blanc.Lift.BrainChain.V370.Board.Admin
import Blanc.Lift.BrainChain.V370.Board.VerdictGrade
import Blanc.Lift.BrainChain.V370.Board.VerdictWorker
import Blanc.Lift.BrainChain.V370.Board.VerdictRule
import Blanc.Lift.BrainChain.V370.Board.Premises
import Blanc.Lift.BrainChain.V370.Staking.Guards
import Blanc.Lift.BrainChain.V370.Staking.Writes
import Blanc.Lift.BrainChain.V370.Board.FinalizeSettled
import Blanc.Lift.BrainChain.Witness.V370.Finalize
import Blanc.Lift.BrainChain.Witness.V370.Rule
import Blanc.Lift.BrainChain.Witness.V370.Verdict
import Blanc.Lift.BrainChain.Witness.V370.Guards
import Blanc.Lift.BrainChain.Witness.V370.Lemmas
import Blanc.Lift.BrainChain.Witness.V370.Gate
import Blanc.Lift.BrainChain.Witness.V370.Executor
import Blanc.Lift.BrainChain.Witness.V370.Log
import Blanc.Lift.BrainChain.Witness.V370.Staking

/-!
# Axioms behind every headline theorem

`check.sh` runs this file and fails unless every line printed below names only `propext`,
`Classical.choice` and `Quot.sound`. A `sorry` anywhere in a proof shows up here as `sorryAx`, and
`native_decide` as `Lean.ofReduceBool`.
-/

-- GuardianGate: the certificate, then the theorems.
#print axioms Blanc.Lift.BrainChain.V370.Gate.cert_check
#print axioms Blanc.Lift.BrainChain.V370.Gate.jumps_ok
#print axioms Blanc.Lift.BrainChain.V370.Gate.setPaused_requires_safe_or_watcher
#print axioms Blanc.Lift.BrainChain.V370.Gate.unpause_requires_safe
#print axioms Blanc.Lift.BrainChain.V370.Gate.veto_requires_safe_or_watcher
#print axioms Blanc.Lift.BrainChain.V370.Gate.setWatcher_requires_safe
#print axioms Blanc.Lift.BrainChain.V370.Gate.storage_writes

-- TaskBoard.
#print axioms Blanc.Lift.BrainChain.V370.Board.cert_check
#print axioms Blanc.Lift.BrainChain.V370.Board.jumps_ok
#print axioms Blanc.Lift.BrainChain.V370.Board.setPaused_requires_guardian_or_owner
#print axioms Blanc.Lift.BrainChain.V370.Board.setGuardian_requires_owner
#print axioms Blanc.Lift.BrainChain.V370.Board.setOwner_requires_owner
#print axioms Blanc.Lift.BrainChain.V370.Board.pausedWord_writes_posts
#print axioms Blanc.Lift.BrainChain.V370.Board.verdictSignerWord_writes
#print axioms Blanc.Lift.BrainChain.V370.Board.setVerdictSigner_requires_admin
#print axioms Blanc.Lift.BrainChain.V370.Board.proveVerdict_requires_signer
#print axioms Blanc.Lift.BrainChain.V370.Board.gradeWithVerdict_requires_signer
#print axioms Blanc.Lift.BrainChain.V370.Board.grade_accepts_only_verified
#print axioms Blanc.Lift.BrainChain.V370.Board.proveVerdict_signed_accepting
#print axioms Blanc.Lift.BrainChain.V370.Board.gradeWithVerdict_signed_accepting
#print axioms Blanc.Lift.BrainChain.V370.Board.proveVerdict_signed_worker
#print axioms Blanc.Lift.BrainChain.V370.Board.gradeWithVerdict_signed_worker
#print axioms Blanc.Lift.BrainChain.V370.Board.rule_pays_only_verified
#print axioms Blanc.Lift.BrainChain.V370.Board.ruleAppeal_pays_only_verified

-- DecisionExecutor.
#print axioms Blanc.Lift.BrainChain.V370.Executor.cert_check
#print axioms Blanc.Lift.BrainChain.V370.Executor.jumps_ok
#print axioms Blanc.Lift.BrainChain.V370.Executor.veto_requires_guardian
#print axioms Blanc.Lift.BrainChain.V370.Executor.clearVeto_requires_admin
#print axioms Blanc.Lift.BrainChain.V370.Executor.setGuardian_requires_admin
#print axioms Blanc.Lift.BrainChain.V370.Executor.execute_requires_open_change
#print axioms Blanc.Lift.BrainChain.V370.Executor.execute_marks_before_calls

-- TaskBoard payments.
#print axioms Blanc.Lift.BrainChain.V370.Board.safeTransfer_call
#print axioms Blanc.Lift.BrainChain.V370.Board.settle_refund
#print axioms Blanc.Lift.BrainChain.V370.Board.finalize_refunds_poster
#print axioms Blanc.Lift.BrainChain.V370.Board.safeTransfer_returned
#print axioms Blanc.Lift.BrainChain.V370.Board.settle_pay
#print axioms Blanc.Lift.BrainChain.V370.Board.finalize_pays_graded
#print axioms Blanc.Lift.BrainChain.V370.Board.finalize_pays_disputed
#print axioms Blanc.Lift.BrainChain.V370.Board.finalize_pays_ruled
#print axioms Blanc.Lift.BrainChain.V370.Board.bond114_call
#print axioms Blanc.Lift.BrainChain.V370.Board.finalize_pays_appealed
#print axioms Blanc.Lift.BrainChain.V370.Board.finalize_no_call_status6
#print axioms Blanc.Lift.BrainChain.V370.Board.finalize_no_call_status7
#print axioms Blanc.Lift.BrainChain.V370.Board.finalize_pays_on_acceptance
#print axioms Blanc.Lift.BrainChain.V370.Board.req148_returned
#print axioms Blanc.Lift.BrainChain.V370.Board.req148_inside
#print axioms Blanc.Lift.BrainChain.V370.Board.bond114_gen_call
#print axioms Blanc.Lift.BrainChain.V370.Board.bond114_gen_returned
#print axioms Blanc.Lift.BrainChain.V370.Board.rule_pays_on_ruling
#print axioms Blanc.Lift.BrainChain.V370.Board.ruleAppeal_pays_on_ruling
#print axioms Blanc.Lift.BrainChain.V370.Board.req148F_returned
#print axioms Blanc.Lift.BrainChain.V370.Board.rule_pays_on_ruling_by_log
#print axioms Blanc.Lift.BrainChain.V370.Board.ruleAppeal_pays_on_ruling_by_log
#print axioms Blanc.Lift.BrainChain.Log.record_requires_fresh_attestation
#print axioms Blanc.Lift.BrainChain.Log.setMaxAttestationAge_requires_owner_in_bounds
#print axioms Blanc.Lift.BrainChain.Log.freshWord_writes
#print axioms Blanc.Lift.BrainChain.Log.cert_check
#print axioms Blanc.Lift.BrainChain.Log.jumps_ok
#print axioms Blanc.Lift.BrainChain.V370.Staking.cert_check
#print axioms Blanc.Lift.BrainChain.V370.Staking.jumps_ok
#print axioms Blanc.Lift.BrainChain.V370.Staking.setSlasher_requires_owner
#print axioms Blanc.Lift.BrainChain.V370.Staking.setOwner_requires_owner
#print axioms Blanc.Lift.BrainChain.V370.Staking.hold_requires_slasher
#print axioms Blanc.Lift.BrainChain.V370.Staking.release_requires_slasher
#print axioms Blanc.Lift.BrainChain.V370.Staking.slash_requires_slasher
#print axioms Blanc.Lift.BrainChain.V370.Staking.slashers_writes
#print axioms Blanc.Lift.BrainChain.V370.Staking.frame_writes

-- The premises are met, the run-free premises they replace are false, and address 1 answers as the
-- precompile.
#print axioms Blanc.Lift.BrainChain.V370.Board.runFree_replies_refuted
#print axioms Blanc.Lift.BrainChain.V370.Board.finalize_never_calls_status6
#print axioms Blanc.Lift.BrainChain.V370.Board.finalize_never_calls_status7
#print axioms Blanc.Lift.BrainChain.Witness.V370.finalize_pays_graded_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.finalize_pays_graded_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.finalize_pays_disputed_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.finalize_pays_disputed_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.finalize_pays_ruled_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.finalize_pays_ruled_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.finalize_pays_appealed_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.finalize_pays_appealed_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.finalize_refunds_poster_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.finalize_refunds_poster_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.finalize_pays_on_acceptance_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.finalize_pays_on_acceptance_refund_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.finalize_pays_on_acceptance_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.finalize_never_calls_status6_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.finalize_never_calls_status7_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.finalize_never_calls_status6_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.finalize_never_calls_status7_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.rule_pays_on_ruling_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.rule_pays_on_ruling_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.ruleAppeal_pays_on_ruling_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.ruleAppeal_pays_on_ruling_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.rule_pays_only_verified_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.rule_pays_only_verified_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.ruleAppeal_pays_only_verified_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.ruleAppeal_pays_only_verified_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.proveVerdict_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.proveVerdict_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.gradeWithVerdict_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.gradeWithVerdict_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.grade_accepts_only_verified_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.Guards.setPaused_requires_guardian_or_owner_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.Guards.setPaused_requires_guardian_or_owner_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.Guards.setPaused_by_stranger_reverts
#print axioms Blanc.Lift.BrainChain.Witness.V370.Guards.setGuardian_requires_owner_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.Guards.setGuardian_requires_owner_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.Guards.setOwner_requires_owner_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.Guards.setOwner_requires_owner_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.Guards.pausedWord_writes_posts_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.Guards.pausedWord_writes_posts_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.Guards.setVerdictSigner_requires_admin_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.Guards.setVerdictSigner_requires_admin_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.Guards.verdictSignerWord_writes_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.Guards.verdictSignerWord_writes_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.safeTransfer_call_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.safeTransfer_call_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.safeTransfer_returned_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.settle_pay_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.settle_pay_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.settle_refund_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.settle_refund_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.bond114_call_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.bond114_call_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.bond114_gen_call_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.bond114_gen_returned_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.req148_inside_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.req148_inside_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.req148_returned_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.Gate.setPaused_requires_safe_or_watcher_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.Gate.setPaused_requires_safe_or_watcher_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.Gate.unpause_requires_safe_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.Gate.unpause_requires_safe_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.Gate.unpause_by_watcher_reverts
#print axioms Blanc.Lift.BrainChain.Witness.V370.Gate.veto_requires_safe_or_watcher_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.Gate.veto_requires_safe_or_watcher_safe_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.Gate.veto_requires_safe_or_watcher_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.Gate.setWatcher_requires_safe_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.Gate.setWatcher_requires_safe_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.Gate.storage_writes_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.Gate.storage_writes_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.Executor.veto_requires_guardian_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.Executor.veto_requires_guardian_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.Executor.clearVeto_requires_admin_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.Executor.clearVeto_requires_admin_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.Executor.setGuardian_requires_admin_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.Executor.setGuardian_requires_admin_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.Executor.execute_requires_open_change_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.Executor.execute_requires_open_change_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.Executor.execute_marks_before_calls_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.Executor.execute_marks_before_calls_call_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.Executor.execute_marks_before_calls_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.Log.record_requires_fresh_attestation_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.Log.record_requires_fresh_attestation_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.Log.stale_record_reverts
#print axioms Blanc.Lift.BrainChain.Witness.V370.Log.setMaxAttestationAge_requires_owner_in_bounds_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.Log.setMaxAttestationAge_requires_owner_in_bounds_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.Log.setMaxAttestationAge_by_stranger_reverts
#print axioms Blanc.Lift.BrainChain.Witness.V370.Log.freshWord_writes_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.Log.freshWord_writes_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.Staking.setSlasher_requires_owner_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.Staking.setSlasher_requires_owner_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.Staking.setOwner_requires_owner_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.Staking.setOwner_requires_owner_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.Staking.hold_requires_slasher_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.Staking.hold_requires_slasher_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.Staking.hold_by_stranger_reverts
#print axioms Blanc.Lift.BrainChain.Witness.V370.Staking.release_requires_slasher_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.Staking.release_requires_slasher_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.Staking.slash_requires_slasher_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.Staking.slash_requires_slasher_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.Staking.slashers_writes_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.Staking.slashers_writes_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.V370.Staking.frame_writes_exercised
#print axioms Blanc.Lift.BrainChain.Witness.V370.Staking.frame_writes_satisfiable
