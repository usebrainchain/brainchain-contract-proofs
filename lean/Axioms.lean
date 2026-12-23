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
import Blanc.Lift.BrainChain.Board.RulingLog
import Blanc.Lift.BrainChain.Board.RulePaysLog
import Blanc.Lift.BrainChain.Board.AppealLog
import Blanc.Lift.BrainChain.Board.Premises
import Blanc.Lift.BrainChain.Board.FinalizeSettled
import Blanc.Lift.BrainChain.Witness.Lemmas
import Blanc.Lift.BrainChain.Witness.BoardGuards
import Blanc.Lift.BrainChain.Witness.Gate
import Blanc.Lift.BrainChain.Witness.Executor

/-!
# Axioms behind every headline theorem

`check.sh` runs this file and fails unless every line printed below names only `propext`,
`Classical.choice` and `Quot.sound`. A `sorry` anywhere in a proof shows up here as `sorryAx`, and
`native_decide` as `Lean.ofReduceBool`.
-/

-- GuardianGate: the certificate, then the theorems.
#print axioms Blanc.Lift.BrainChain.Gate.cert_check
#print axioms Blanc.Lift.BrainChain.Gate.jumps_ok
#print axioms Blanc.Lift.BrainChain.Gate.setPaused_requires_safe_or_watcher
#print axioms Blanc.Lift.BrainChain.Gate.unpause_requires_safe
#print axioms Blanc.Lift.BrainChain.Gate.veto_requires_safe_or_watcher
#print axioms Blanc.Lift.BrainChain.Gate.setWatcher_requires_safe
#print axioms Blanc.Lift.BrainChain.Gate.storage_writes

-- TaskBoard.
#print axioms Blanc.Lift.BrainChain.Board.cert_check
#print axioms Blanc.Lift.BrainChain.Board.jumps_ok
#print axioms Blanc.Lift.BrainChain.Board.setPaused_requires_guardian_or_owner
#print axioms Blanc.Lift.BrainChain.Board.setGuardian_requires_owner
#print axioms Blanc.Lift.BrainChain.Board.setOwner_requires_owner
#print axioms Blanc.Lift.BrainChain.Board.pausedWord_writes

-- DecisionExecutor.
#print axioms Blanc.Lift.BrainChain.Executor.cert_check
#print axioms Blanc.Lift.BrainChain.Executor.jumps_ok
#print axioms Blanc.Lift.BrainChain.Executor.veto_requires_guardian
#print axioms Blanc.Lift.BrainChain.Executor.clearVeto_requires_admin
#print axioms Blanc.Lift.BrainChain.Executor.setGuardian_requires_admin
#print axioms Blanc.Lift.BrainChain.Executor.execute_requires_open_change
#print axioms Blanc.Lift.BrainChain.Executor.execute_marks_before_call

-- TaskBoard payments.
#print axioms Blanc.Lift.BrainChain.Board.safeTransfer_call
#print axioms Blanc.Lift.BrainChain.Board.settle_refund
#print axioms Blanc.Lift.BrainChain.Board.finalize_refunds_poster
#print axioms Blanc.Lift.BrainChain.Board.safeTransfer_returned
#print axioms Blanc.Lift.BrainChain.Board.settle_pay
#print axioms Blanc.Lift.BrainChain.Board.finalize_pays_graded
#print axioms Blanc.Lift.BrainChain.Board.finalize_pays_disputed
#print axioms Blanc.Lift.BrainChain.Board.finalize_pays_ruled
#print axioms Blanc.Lift.BrainChain.Board.bond114_call
#print axioms Blanc.Lift.BrainChain.Board.finalize_pays_appealed
#print axioms Blanc.Lift.BrainChain.Board.finalize_no_call_status6
#print axioms Blanc.Lift.BrainChain.Board.finalize_no_call_status7
#print axioms Blanc.Lift.BrainChain.Board.finalize_pays_on_acceptance
#print axioms Blanc.Lift.BrainChain.Board.req148_returned
#print axioms Blanc.Lift.BrainChain.Board.req148_inside
#print axioms Blanc.Lift.BrainChain.Board.bond114_gen_call
#print axioms Blanc.Lift.BrainChain.Board.bond114_gen_returned
#print axioms Blanc.Lift.BrainChain.Board.rule_pays_on_ruling
#print axioms Blanc.Lift.BrainChain.Board.ruleAppeal_pays_on_ruling
#print axioms Blanc.Lift.BrainChain.Board.req148F_returned
#print axioms Blanc.Lift.BrainChain.Board.rule_pays_on_ruling_by_log
#print axioms Blanc.Lift.BrainChain.Board.ruleAppeal_pays_on_ruling_by_log

-- The run-free reply bound is false; paid and refunded tasks never call.
#print axioms Blanc.Lift.BrainChain.Board.runFree_replies_refuted
#print axioms Blanc.Lift.BrainChain.Board.finalize_never_calls_status6
#print axioms Blanc.Lift.BrainChain.Board.finalize_never_calls_status7

-- Witnesses: every theorem's premises hold at once, and in the case it is about.
#print axioms Blanc.Lift.BrainChain.Witness.Board.finalize_pays_graded_exercised
#print axioms Blanc.Lift.BrainChain.Witness.Board.finalize_pays_graded_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.Board.finalize_pays_disputed_exercised
#print axioms Blanc.Lift.BrainChain.Witness.Board.finalize_pays_disputed_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.Board.finalize_pays_ruled_exercised
#print axioms Blanc.Lift.BrainChain.Witness.Board.finalize_pays_ruled_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.Board.finalize_pays_appealed_exercised
#print axioms Blanc.Lift.BrainChain.Witness.Board.finalize_pays_appealed_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.Board.finalize_refunds_poster_exercised
#print axioms Blanc.Lift.BrainChain.Witness.Board.finalize_refunds_poster_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.Board.finalize_pays_on_acceptance_exercised
#print axioms Blanc.Lift.BrainChain.Witness.Board.finalize_pays_on_acceptance_refund_exercised
#print axioms Blanc.Lift.BrainChain.Witness.Board.finalize_pays_on_acceptance_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.Board.finalize_never_calls_status6_exercised
#print axioms Blanc.Lift.BrainChain.Witness.Board.finalize_never_calls_status7_exercised
#print axioms Blanc.Lift.BrainChain.Witness.Board.finalize_never_calls_status6_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.Board.finalize_never_calls_status7_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.Board.rule_pays_on_ruling_exercised
#print axioms Blanc.Lift.BrainChain.Witness.Board.rule_pays_on_ruling_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.Board.ruleAppeal_pays_on_ruling_exercised
#print axioms Blanc.Lift.BrainChain.Witness.Board.ruleAppeal_pays_on_ruling_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.Board.setPaused_requires_guardian_or_owner_exercised
#print axioms Blanc.Lift.BrainChain.Witness.Board.setPaused_requires_guardian_or_owner_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.Board.setPaused_by_stranger_reverts
#print axioms Blanc.Lift.BrainChain.Witness.Board.setGuardian_requires_owner_exercised
#print axioms Blanc.Lift.BrainChain.Witness.Board.setGuardian_requires_owner_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.Board.setOwner_requires_owner_exercised
#print axioms Blanc.Lift.BrainChain.Witness.Board.setOwner_requires_owner_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.Board.pausedWord_writes_exercised
#print axioms Blanc.Lift.BrainChain.Witness.Board.pausedWord_writes_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.Board.safeTransfer_call_exercised
#print axioms Blanc.Lift.BrainChain.Witness.Board.safeTransfer_call_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.Board.safeTransfer_returned_exercised
#print axioms Blanc.Lift.BrainChain.Witness.Board.settle_pay_exercised
#print axioms Blanc.Lift.BrainChain.Witness.Board.settle_pay_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.Board.settle_refund_exercised
#print axioms Blanc.Lift.BrainChain.Witness.Board.settle_refund_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.Board.bond114_call_exercised
#print axioms Blanc.Lift.BrainChain.Witness.Board.bond114_call_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.Board.bond114_gen_call_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.Board.bond114_gen_returned_exercised
#print axioms Blanc.Lift.BrainChain.Witness.Board.req148_inside_exercised
#print axioms Blanc.Lift.BrainChain.Witness.Board.req148_inside_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.Board.req148_returned_exercised
#print axioms Blanc.Lift.BrainChain.Witness.Gate.setPaused_requires_safe_or_watcher_exercised
#print axioms Blanc.Lift.BrainChain.Witness.Gate.setPaused_requires_safe_or_watcher_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.Gate.unpause_requires_safe_exercised
#print axioms Blanc.Lift.BrainChain.Witness.Gate.unpause_requires_safe_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.Gate.unpause_by_watcher_reverts
#print axioms Blanc.Lift.BrainChain.Witness.Gate.veto_requires_safe_or_watcher_exercised
#print axioms Blanc.Lift.BrainChain.Witness.Gate.veto_requires_safe_or_watcher_safe_exercised
#print axioms Blanc.Lift.BrainChain.Witness.Gate.veto_requires_safe_or_watcher_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.Gate.setWatcher_requires_safe_exercised
#print axioms Blanc.Lift.BrainChain.Witness.Gate.setWatcher_requires_safe_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.Gate.storage_writes_exercised
#print axioms Blanc.Lift.BrainChain.Witness.Gate.storage_writes_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.Executor.veto_requires_guardian_exercised
#print axioms Blanc.Lift.BrainChain.Witness.Executor.veto_requires_guardian_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.Executor.clearVeto_requires_admin_exercised
#print axioms Blanc.Lift.BrainChain.Witness.Executor.clearVeto_requires_admin_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.Executor.setGuardian_requires_admin_exercised
#print axioms Blanc.Lift.BrainChain.Witness.Executor.setGuardian_requires_admin_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.Executor.execute_requires_open_change_exercised
#print axioms Blanc.Lift.BrainChain.Witness.Executor.execute_requires_open_change_satisfiable
#print axioms Blanc.Lift.BrainChain.Witness.Executor.execute_marks_before_call_exercised
#print axioms Blanc.Lift.BrainChain.Witness.Executor.execute_marks_before_call_satisfiable
