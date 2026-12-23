# Contract set 3.7.0: claims and where they are stated

Contract set 3.7.0 as deployed on BrainChain testnet (chain 274630, blocks 10444 to 10469): the GuardianGate, TaskBoard, DecisionExecutor, DecisionLog and WorkerStaking. Their addresses and bytes are in `set.sh` and `onchain/`; `README.md` in this directory says what changes for the mainnet deployment.

40 of the 42 set 3.6.0 theorems have a 3.7.0 counterpart with the same name and the same statement, read against the new bytes. The statements differ from the 3.6.0 ones only where the contracts do: the board's task records sit in mapping slot 11 and its appeal records in 12, and the immutables (the owners' account in the gate, the DecisionLog, the payment token and the staking contract in the board and the executor) are the set's own. Two 3.6.0 statements no longer hold because their functions changed; each has a replacement (below). Supporting lemmas keep their 3.6.0 names, which carry 3.6.0 entry numbers (`bond114_call`, `req148F_returned`); their documentation gives the 3.7.0 numbers.

Paths are in the patched Blanc tree at commit `5ddc088` (`work/blanc` after `SET=3.7.0 ./check.sh`), under `Blanc/Lift/BrainChain/V370/`, except the DecisionLog's, which are under `Blanc/Lift/BrainChain/Log/`. The last column is the line in `set-3.7.0/lean/Claims.lean` where the exact statement is pinned. Names are in `Blanc.Lift.BrainChain.V370` (the DecisionLog's in `Blanc.Lift.BrainChain`). The premises every theorem carries are the 3.6.0 ones, listed in the repository's README.

## What the 3.7.0 board changes under the proofs

- **Settlement follows the held flag.** `_settle` releases the worker's stake when the task's `held` flag (byte 0 of record word 11) is set; 3.6.0 asked the staking contract `isWorkerId` with a `STATICCALL` first. The settlement walks (`Board/Settle.lean`, `Board/PaySettle.lean`) follow the new code, which has one external call fewer; the statements keep their premises, including the bound on the staking reply, which the new proofs no longer use.
- **Slash only on a confident ruling, of a held stake.** After a ruling's settlement the board checks the ruling's `confident` flag, the worker's own dispute and the `held` flag before the staking call (`Board/FinalizeRuled.lean`). The statements already allowed a call to the staking contract there.
- **A paying ruling passes the verdict check.** `rule` and `ruleAppeal` run `_requireVerdict` before they settle a payment: it reads the task's statement hash (record word 10) and `verified` flag (byte 1 of word 11), leaves memory as it was, and reverts or returns (`verdict147_returned`).
- **Windows held while paused.** `finalize`, `rule` and `ruleAppeal` compute when a window closes with `_closes`, which reads the board's paused time; the walks go through `closes116_returned`.
- **Return-data check inlined.** The new bytes inline OpenZeppelin's `verifyCallResultFromTarget` into the transfer helper; `Board/Pay.lean` walks the inlined code.

## GuardianGate (`Gate`)

| Claim | Lean name | Statement | Pin |
|---|---|---|---|
| A successful `setPaused(bool,string)` was called by the owners' account, or by the watcher with a nonzero `paused` word | `Gate.setPaused_requires_safe_or_watcher` | `Gate/Guards.lean:450` | 63 |
| A successful `setPaused(false, …)` was called by the owners' account | `Gate.unpause_requires_safe` | `Gate/Guards.lean:468` | 73 |
| A successful `veto(uint256,string)` was called by the owners' account or the watcher | `Gate.veto_requires_safe_or_watcher` | `Gate/Guards.lean:483` | 83 |
| A successful `setWatcher(address)` was called by the owners' account | `Gate.setWatcher_requires_safe` | `Gate/Guards.lean:499` | 92 |
| Every `SSTORE` a gate frame executes writes slot 0, in a `setWatcher` call by the owners' account | `Gate.storage_writes` | `Gate/Writes.lean:33` | 101 |
| The certificate checks against the 1,480 deployed bytes | `Gate.cert_check` | `Gate/Check.lean:87` | 57 |
| Its jump destinations check against the deployed bytes | `Gate.jumps_ok` | `Gate/Jumps.lean:10` | 60 |

## TaskBoard (`Board`)

| Claim | Lean name | Statement | Pin |
|---|---|---|---|
| A successful `setPaused(bool)` was called by the guardian or the owner | `Board.setPaused_requires_guardian_or_owner` | `Board/Guards.lean:360` | 153 |
| A successful `setGuardian(address)` was called by the owner | `Board.setGuardian_requires_owner` | `Board/Guards.lean:376` | 162 |
| A successful `setOwner(address)` was called by the owner | `Board.setOwner_requires_owner` | `Board/Guards.lean:392` | 171 |
| Every `SSTORE` to slot 5 a board frame executes is in `setPaused`, `setGuardian`, `post` or `postRuleGraded`, or at a Keccak-addressed slot the call computed as 5. Replaces 3.6.0's `pausedWord_writes`, which did not name `postRuleGraded`: that function is new and runs the posting code, whose counter-addressed task write the analysis leaves open | `Board.pausedWord_writes_posts` | `Board/Writes.lean:109` | 186 |
| Every `SSTORE` to slot 15, the verdict signer, a board frame executes is in `setVerdictSigner`, `post` or `postRuleGraded`, or at a Keccak-addressed slot the call computed as 15 | `Board.verdictSignerWord_writes` | `Board/Writes.lean:185` | 197 |
| A successful `setVerdictSigner(address)` asked the DecisionLog (`0xe6af…de05`) `owner()` and got the caller's address | `Board.setVerdictSigner_requires_admin` | `Board/Admin.lean:519` | 213 |
| A successful `proveVerdict(uint256,bytes)` ran on a task whose statement hash (record word 10) is not zero, and the frame made a `STATICCALL` to address 1, the ECRECOVER precompile, with 128 bytes of input, whose reply, as address 1 answers it from the world at that node of the frame's own run (`StaticReply`), has a first word whose address is the verdict signer stored in slot 15, which is not zero. When address 1 carries no EIP-7702 delegation in that world, the reply is the precompile's output on the input (`reply_ecrecover`); premise: every `STATICCALL` the frame executes returns fewer than 2^200 bytes (`FrameStaticReplies`) | `Board.proveVerdict_requires_signer` | `Board/Verdict.lean:1119` | 973 |
| The same for a successful `gradeWithVerdict(uint256,uint256,bytes)`; premises: the frame's reply bound, and the task's statement slot is not slot 0, which the reentrancy guard writes first | `Board.gradeWithVerdict_requires_signer` | `Board/Verdict.lean:1146` | 986 |
| A successful `grade(uint256,uint256)` that leaves the task's accepted flag (byte 25 of record word 1) set, on a task whose statement hash at the start is not zero, started with the task's verified flag (byte 1 of record word 11) set; premises: record words 1, 10 and 11 are not slot 0, and the decision's used flag (`keccak256(decisionId ‖ 13)`) is not record word 10 or 11 | `Board.grade_accepts_only_verified` | `Board/VerdictGrade.lean:967` | 1000 |
| A successful `proveVerdict(uint256,bytes)` ran on a task whose statement hash is not zero, and the frame's `STATICCALL` to address 1 (`StaticReply`, as above) answered with the stored, nonzero verdict signer for a 128-byte input whose first 32 bytes are `acceptingVerdictDigest` of the frame, the task id, some worker, the task's result hash (record word 4) and its statement hash; premise: the frame's reply bound | `Board.proveVerdict_signed_accepting` | `Board/VerdictDigest.lean:884` | 1076 |
| The same for a successful `gradeWithVerdict(uint256,uint256,bytes)`; premises: the frame's reply bound, and record words 4 and 10 are not slot 0 | `Board.gradeWithVerdict_signed_accepting` | `Board/VerdictDigest.lean:913` | 1093 |
| `proveVerdict_signed_accepting`, and the worker in the digest is the task's worker id (record word 2) whenever that id is nonzero and fits in 160 bits | `Board.proveVerdict_signed_worker` | `Board/VerdictWorker.lean:456` | 1112 |
| The same for `gradeWithVerdict`; premises as above, and record word 2 is not slot 0 | `Board.gradeWithVerdict_signed_worker` | `Board/VerdictWorker.lean:488` | 1132 |
| Every `CALL` a `rule(id, decisionId)` frame executes is a settlement outcome as in `rule_pays_on_ruling`, and when its payment flag is nonzero on a task with a statement hash, the task's verified flag was set when the frame started; premises: those of `rule_pays_on_ruling` (the frame's own replies before the call), record words 10 and 11 are not slot 0, and the decision's used flag is not record word 10 or 11; the accepted flag and the bounty are read at nodes of the frame's own run | `Board.rule_pays_only_verified` | `Board/VerdictRule.lean:732` | 1156 |
| Every `CALL` a `ruleAppeal(id, decisionId)` frame executes is the appeal bond transfer or a settlement outcome as in `ruleAppeal_pays_on_ruling`, and a paying settlement on a task with a statement hash started with the verified flag set; premises as for `rule_pays_only_verified` | `Board.ruleAppeal_pays_only_verified` | `Board/VerdictRule.lean:890` | 1182 |
| The safe-transfer helper's only external instruction is a `CALL`, without ether, to the token word it was given, whose input is `transfer(to, value)` for the recipient and amount it was given, for any free pointer in range (a supporting lemma for the payment theorems) | `Board.safeTransfer_call` | `Board/Transfer.lean:409` | 401 |
| In a `finalize(id)` frame whose task is stored as Open, Hired or Submitted (status 1, 2 or 3), every `CALL` any run of it executes is the release call to the staking contract or `transfer(poster, bounty)` on the payment token, where the poster is the record's first word as stored at the call (low 20 bytes) and the bounty is the low 16 bytes of the record's second word as stored when `finalize` started; premise: the record's second word is not slot 0, the slot the reentrancy guard writes | `Board.finalize_refunds_poster` | `Board/Finalize.lean:477` | 434 |
| In a settlement with a zero payment flag, every `CALL` any run executes is the release call to the staking contract or the refund `transfer(poster, bounty)` on the payment token, where the poster is the record's first word as stored at the call (low 20 bytes) and the bounty is the low 16 bytes of the record's second word as the settlement started (a supporting lemma for `finalize_refunds_poster`) | `Board.settle_refund` | `Board/Settle.lean:546` | 475 |
| When the safe-transfer helper returns, the free pointer it leaves is at least 96 and at most 2^201 above the one it started with, and the memory still reads as an image with that pointer at 0x40; premise: every reply to a `CALL` of the frame is shorter than 2^200 bytes, which the EVM's gas rule guarantees and the model does not (a supporting lemma for the payout theorems) | `Board.safeTransfer_returned` | `Board/Pay.lean:205` | 461 |
| In a settlement with a nonzero payment flag, every `CALL` any run executes is the release call to the staking contract, the fee transfer (`feeOf w bounty` to the fee slot's address, as stored at the call) or the payee transfer (the bounty less that fee to the payee slot's address, as stored at the call), for some fee-slot word `w`; the bounty is the low 16 bytes of the record's second word as stored when the settlement started; premises: replies shorter than 2^200 bytes, free pointer below 2^160 at entry (a supporting lemma for the payout theorems) | `Board.settle_pay` | `Board/PaySettle.lean:454` | 491 |
| In a `finalize(id)` frame whose task is stored as Graded (status 4), every `CALL` any run of it executes is the release call to the staking contract, the refund `transfer(poster, bounty)` (when the stored accepted flag, byte 25 of the record's second word, is zero), or the fee and payee transfers of `settle_pay` (when it is not); premises as for the refund theorem, plus that every reply the frame receives from its own `CALL` and `STATICCALL` nodes before the call is shorter than 2^200 bytes (`CallReplies`) | `Board.finalize_pays_graded` | `Board/FinalizePay.lean:78` | 530 |
| The same for a task stored as Disputed (status 5) | `Board.finalize_pays_disputed` | `Board/FinalizePay.lean:338` | 547 |
| The same for a task stored as Ruled (status 8), with the payment flag read from byte 18 of the appeal record at `keccak256(id ‖ 12)`, and the release call that follows the settlement included; extra premise: that record's slot is not slot 0 | `Board.finalize_pays_ruled` | `Board/FinalizeRuled.lean:337` | 568 |
| For a bond payout entered with a zero first argument, every `CALL` the run executes is `transfer(appellant, bond)` on the payment token, the appellant being the low 20 bytes of the appeal record's second word and the bond the low 16 bytes of its third, both as stored at the call; premises: free pointer in range (a supporting lemma for the appealed-task theorem) | `Board.bond114_call` | `Board/Bond.lean:119` | 596 |
| In a `finalize(id)` frame whose task is stored as Appealed (status 9), every `CALL` any run of it executes is `transfer(appellant, bond)` on the payment token (the appeal bond, read from the appeal record at `keccak256(id ‖ 12)` as stored at the call), or a call of the settlement: the release, the refund, or the fee and payee transfers, for the ruling flag and bounty as the board's storage held them at a node of the frame's own run after the bond transfer returned (`RunNode`); premises as for the ruled theorem except the slot premise; those two values are not claimed to equal what `finalize` started with | `Board.finalize_pays_appealed` | `Board/FinalizeAppealed.lean:24` | 610 |
| In a `finalize(id)` frame whose task is stored as Paid or Refunded (status 6 or 7), no run reaches a `CALL` | `Board.finalize_no_call_status6`, `Board.finalize_no_call_status7` | `Board/FinalizeSettled.lean:9` | 626, 640 |
| **A task is paid only on acceptance.** For a `finalize(id)` frame whose task is stored in any status from 1 to 9, every `CALL` any run of it executes is, by the stored status: for 1 to 3 the release or the refund to the poster; for 4 and 5 the release, the refund when the stored accepted flag is zero, or the fee and payee transfers when it is not; for 8 the same on the stored ruling flag; for 9 the appeal bond's transfer to the appellant or a settlement call as in the appealed-task theorem; for 6 and 7 there is none. Premises: the usual frame ones, the stored record slots not slot 0, and every reply the frame receives from its own `CALL` and `STATICCALL` nodes before the call is shorter than 2^200 bytes (`CallReplies`) | `Board.finalize_pays_on_acceptance` | `Board/FinalizeAll.lean:15` | 654 |
| The ruling check the board makes before applying a ruling (three `STATICCALL`s to the DecisionLog) reaches no external instruction other than a `STATICCALL`, whatever the replies | `Board.req148_inside` | `Board/Ruling.lean:108` | 720 |
| When the ruling check returns, the memory reads as an image with a free pointer `q` at least 96 and at most 2^203 above the start, a result word is on the stack, and only the board's storage changed; premises: every reply to a `STATICCALL` is shorter than 2^200 bytes, the free pointer starts below 2^239; the decoded words are not tracked | `Board.req148_returned` | `Board/Ruling.lean:520` | 706 |
| For an appeal bond payout (entry 121) entered with any first argument, every `CALL` any run executes is `transfer(r, bond)` on the payment token for one of four recipients as the board stored them (the appellant, the task's slot 7 address, the task's poster, the task's slot 6 address) and the bond the low 16 bytes of the appeal record's third word; storage is unchanged up to the call | `Board.bond114_gen_call`, `Board.bond114_gen_returned` | `Board/RuleWalk.lean:48` | 734, 747 |
| **A ruling pays only as its flag allows.** In a `rule(id, decisionId)` frame at `pc = 0`, every `CALL` any run executes (prefix reach, no success premise) is the staking release, the refund to the poster, or the fee and payee transfers of the task, for a payment flag that is the task's accepted flag as the board read it, or 0, or 1, and the bounty as the board stored it when the settlement began, both read from the world at nodes of the frame's own run before the call (`RunNode`); premise: every reply the frame receives from its own `CALL` and `STATICCALL` nodes before the call is shorter than 2^200 bytes (`CallReplies`). What the DecisionLog returned is not tracked, and neither is the history of the stored words | `Board.rule_pays_on_ruling` | `Board/RulePays.lean:23` | 764 |
| **An appealed ruling pays only as its flag allows.** In a `ruleAppeal(id, decisionId)` frame at `pc = 0`, every `CALL` any run executes is the appeal bond's transfer (the amount the low 16 bytes of the appeal record's third word, to one of the four recipients above) or a settlement of the task for a flag that is the appeal record's ruled flag as the board read it, or 0, or 1, with the bounty as stored when the settlement began, the bond's words, the flag and the bounty read at nodes of the frame's own run; same premise and same limits | `Board.ruleAppeal_pays_on_ruling` | `Board/AppealPays.lean:24` | 785 |
| When the ruling check returns, its three `STATICCALL`s to the DecisionLog (`0xe6af…de05`) were successful, each a lifted step of the run answered from the world that step started in (`StaticStep`): `brain()` (`0xf956d3af`) with a word whose address bytes are the caller's, `get(decisionId)` (`0x9507d39a` and the decision id) with a record of at least 192 bytes, and the confirmation read `latestOf` (`0x5396f4e8`, the record's subject word and the Ruling kind 3) with a first word equal to the decision id. The record's answer word (word 3) and confidence word (word 4) are in the returned memory at the struct the check returns, as the log sent them; memory facts are carried through the decoders as a list of byte windows | `Board.req148F_returned` | `Board/RulingLog.lean:16` | 836 |
| **A ruling pays only as the DecisionLog's record says.** In a `rule(id, decisionId)` frame at `pc = 0`, every `CALL` any run executes (prefix reach, no success premise) is the staking release, the refund to the poster, or the fee and payee transfers of the task, for a flag that is a function of the record the DecisionLog returned: below the task's confidence threshold (slot 7, bits 208 to 223) the task's accepted flag stands, at or above it the flag is 1 exactly when the record's answer word is 1 (`RulingFlag`). The run made the three successful reads above, each a `STATICCALL` node of the frame's own run answered from that node's world (`StaticReply`); the threshold, the accepted flag and the bounty are read at nodes of the same run (`RunNode`). Premise: every reply the frame receives from its own `CALL` and `STATICCALL` nodes before the call is shorter than 2^200 bytes (`CallReplies`). Not claimed: the bounty beyond "as stored when the settlement began", the history of the stored words, the record's subject and kind words | `Board.rule_pays_on_ruling_by_log` | `Board/RulePaysLog.lean:308` | 858 |
| **An appealed ruling pays only as the DecisionLog's second record says.** In a `ruleAppeal(id, decisionId)` frame at `pc = 0`, every `CALL` any run executes is either the appeal bond's transfer (one of four stored addresses, as before) or a settlement whose flag is a function of the second record (`AppealFlag`): the standing ruling's flag, reversed exactly when the confidence reaches the threshold and the answer word and the standing flag disagree. The same three successful reads as `StaticReply` nodes, the flags, the bond's words and the bounty read at nodes of the run, and the same premise. The bond's recipient is not tied to the record | `Board.ruleAppeal_pays_on_ruling_by_log` | `Board/AppealLog.lean:411` | 901 |
| The certificate checks against the 21,159 deployed bytes | `Board.cert_check` | `Board/Check.lean:48` | 147 |
| Its jump destinations check against the deployed bytes | `Board.jumps_ok` | `Board/Jumps.lean:10` | 150 |

## The premises can hold (`Board.Premises`)

| Claim | Lean name | Statement | Pin |
|---|---|---|---|
| The Keccak-256 slot premises of the `finalize` theorems hold for task 1 | `Board.taskSlot_witness` | `Board/Premises.lean:38` | 1424 |
| The record-word and used-flag premises of the verdict and ruling theorems hold for task 1 and decision 1 | `Board.recordSlot_witness` | `Board/Premises.lean:43` | 1427 |
| The payment theorems' reply premise holds of every frame up to its own first node | `Board.replies_witness` | `Board/Premises.lean:50` | 1434 |
| The verdict theorems' reply premise holds of every frame that makes no `STATICCALL` | `Board.frameReplies_of_staticFree` | `Board/Premises.lean:54` | 1437 |
| The reply premise these theorems carried until 23 December 2026, a bound on every reply the model allows from any machine state, is false for every frame that can still call (`depth ≠ 0`) | `Board.runFree_replies_refuted` | `Board/Premises.lean:63` | 1444 |
| A stored word read from a world that nothing ties to the run can be any word, which is why the conclusions now name nodes of the run | `Board.free_word` | `Board/Premises.lean:81` | 1451 |
| On a covered fork, a static call to address 1 from a world in which address 1 carries no EIP-7702 delegation answers with the precompile's output on its input | `Board.answered_ecrecover` | `Board/Premises.lean:89` | 1456 |
| The node of a `StaticReply` to address 1 lies on the frame's own run, and when address 1 carries no delegation in its world, the reply is the precompile's output | `Board.reply_ecrecover` | `Board/Premises.lean:102` | 1463 |
| An account without code carries no EIP-7702 delegation | `Board.empty_code_undelegated` | `Board/Premises.lean:110` | 1470 |
| The slot premise of the `execute` theorems holds for change 1 | `Executor.changeSlot_witness` | `Board/Premises.lean:120` | 1480 |
| The slot premise of `slash_requires_slasher` holds for address 1 | `Staking.slasherSlot_witness` | `Board/Premises.lean:130` | 1488 |

## DecisionExecutor (`Executor`)

| Claim | Lean name | Statement | Pin |
|---|---|---|---|
| A successful `veto(uint256)` was called by the guardian | `Executor.veto_requires_guardian` | `Executor/Guards.lean:750` | 274 |
| A successful `clearVeto(address,bytes4)` asked the DecisionLog `owner()` and got the caller's address | `Executor.clearVeto_requires_admin` | `Executor/Guards.lean:768` | 283 |
| A successful `setGuardian(address)` asked the DecisionLog `owner()` and got the caller's address | `Executor.setGuardian_requires_admin` | `Executor/Guards.lean:787` | 293 |
| A successful `execute(id)` found the change's `executed` and `vetoed` flags clear and the time inside `[eta, eta + 14 days]` | `Executor.execute_requires_open_change` | `Executor/Execute.lean:270` | 303 |
| Every external instruction an `execute(id)` frame executes is a `STATICCALL` or a `CALL`, over storage in which the change's record word is already `markExecuted` of the starting word. Replaces 3.6.0's `execute_marks_before_call` ("is a `CALL`"): `execute` now asks the DecisionLog `latestOf` with a `STATICCALL` after the mark and before the change's `CALL` | `Executor.execute_marks_before_calls` | `Executor/Marks.lean:153` | 322 |
| The certificate checks against the 10,598 deployed bytes | `Executor.cert_check` | `Executor/Check.lean:34` | 268 |
| Its jump destinations check against the deployed bytes | `Executor.jumps_ok` | `Executor/Jumps.lean:10` | 271 |

## DecisionLog (`Log`)

BrainChain testnet (chain 274630), `0xe6AF592Bd28eF095E5bA16af09EFA03f7c5deE05`, 6,181 bytes, sha256 `cd5c5ab567ed4c3c589f449c8d9c50f77fce4ea6eaf25470c2f0ca3eb29274d0`. Paths are in the patched tree at commit `ea0cea0`.

| Claim | Lean name | Statement | Pin |
|---|---|---|---|
| A successful `record(…)` ran with the attestation verifier (slot 6) zero, or with the block time at most `attestedAt + maxAttestationAge` (bytes 0 to 7 and 8 to 15 of slot 12); nothing is assumed about the caller | `Log.record_requires_fresh_attestation` | `Log/Guards.lean:523` | 1274 |
| A successful `setMaxAttestationAge(uint64)` was called by the owner (slot 0), with an age from 21,600 to 604,800 seconds | `Log.setMaxAttestationAge_requires_owner_in_bounds` | `Log/Guards.lean:543` | 1285 |
| Every `SSTORE` to slot 12 a DecisionLog frame executes is in a call to `setMaxAttestationAge`, `setBrain`, `attestBrain` or `record`, or at a Keccak slot the call computed as 12 | `Log.freshWord_writes` | `Log/Writes.lean:97` | 1296 |
| The certificate checks against the 6,181 deployed bytes | `Log.cert_check` | `Log/Check.lean:27` | 1268 |
| Its jump destinations check against the deployed bytes | `Log.jumps_ok` | `Log/Jumps.lean:10` | 1271 |

| Name | Meaning | Definition | Pin |
|---|---|---|---|
| `Log.ownerIn`, `Log.attestationIn` | the low 20 bytes of slot 0 and of slot 6 of the frame's starting storage | `Log/Guards.lean:36`, `:39` | 1220, 1224 |
| `Log.freshWord`, `Log.attestedAtIn`, `Log.maxAttestationAgeIn` | slot 12; its value modulo 2^64; its value divided by 2^64, modulo 2^64 | `Log/Guards.lean:42`, `:45`, `:48` | 1228, 1231, 1235 |
| `Log.minAttestationAge`, `Log.maxAttestationAgeBound` | 21,600 and 604,800 | `Log/Guards.lean:57`, `:60` | 1251, 1254 |
| `Log.recordSelector`, `Log.setMaxAttestationAgeSelector`, `Log.setBrainSelector`, `Log.attestBrainSelector` | `0x80350e4d`, `0xe37e71d4`, `0xb0d177ca`, `0x19ffc669` | `Log/Guards.lean:51`, `Log/Writes.lean:28`, `:31` | 1239 |
| `Log.HashSlot`, `Log.hashShaped` | a slot a root write site computes with Keccak-256 from the frame's calldata | `Log/Writes.lean:89` | 1257, 1262 |

## WorkerStaking (`Staking`)

BrainChain testnet (chain 274630), `0xb770D0dCAF48E463e37aa04651E82b9a442EA7F1`, 5,703 bytes, sha256 `1bab07e8b79e3480a6a8cc6afa9e2ac6e3e6e874172c110654e28d50db49e35c`. One staking contract serves every task board set; the boards it lets hold, release or slash stakes are its slashers. Paths are in the patched tree at commit `ea0cea0`.

| Claim | Lean name | Statement | Pin |
|---|---|---|---|
| A successful `setSlasher(address,bool)` was called by the owner (slot 1) | `Staking.setSlasher_requires_owner` | `Staking/Guards.lean:480` | 1351 |
| A successful `setOwner(address)` was called by the owner | `Staking.setOwner_requires_owner` | `Staking/Guards.lean:496` | 1360 |
| A successful `hold(…)` was called by an account whose slasher flag is set | `Staking.hold_requires_slasher` | `Staking/Guards.lean:512` | 1369 |
| A successful `release(…)` was called by an account whose slasher flag is set | `Staking.release_requires_slasher` | `Staking/Guards.lean:528` | 1378 |
| A successful `slash(…)` was called by an account whose slasher flag is set; premise: the caller's slasher slot is not slot 0, the slot the reentrancy guard writes | `Staking.slash_requires_slasher` | `Staking/Guards.lean:545` | 1387 |
| Every `SSTORE` to an account's slasher slot a staking frame executes is in `setSlasher`, unless that slot equals one of the other slots the contract writes (`OtherSlot`) | `Staking.slashers_writes` | `Staking/Writes.lean:510` | 1397 |
| Every `SSTORE` a `hold`, `release` or `slash` frame executes is to an `OtherSlot`: slot 0, 1 or 3, or a worker's stake or held-task record | `Staking.frame_writes` | `Staking/Writes.lean:379` | 1406 |
| The certificate checks against the 5,703 deployed bytes | `Staking.cert_check` | `Staking/Check.lean:26` | 1345 |
| Its jump destinations check against the deployed bytes | `Staking.jumps_ok` | `Staking/Jumps.lean:10` | 1348 |

| Name | Meaning | Definition | Pin |
|---|---|---|---|
| `Staking.code` | the certified bytes | `Staking/Cert.lean:11` |  |
| `Staking.ownerIn` | the address in slot 1 of the frame's own storage | `Staking/Guards.lean:33` | 1315 |
| `Staking.slasherSlot`, `Staking.slasherFlag` | `keccak256(account ‖ 2)`; the low byte of that slot in the frame's own storage | `Staking/Guards.lean:36`, `:39` | 1319, 1322 |
| `Staking.setSlasherSelector`, `Staking.setOwnerSelector`, `Staking.holdSelector`, `Staking.releaseSelector`, `Staking.slashSelector` | `0x52348080`, `0x13af4035`, `0xa7e21e80`, `0x19165587`, `0xc96be4cb` | `Staking/Guards.lean:43` | 1326 |
| `Staking.OtherSlot` | slot 0, 1 or 3, or `keccak256(x ‖ 4)`, the word after it, or `keccak256(x ‖ 5)` for some `x` | `Staking/Writes.lean:30` | 1341 |

## Definitions the statements unfold to

| Name | Meaning | Definition | Pin |
|---|---|---|---|
| `Gate.code`, `Board.code`, `Executor.code` | the certified bytes | `Gate/Cert.lean:11`, `Board/Cert.lean:1352`, `Executor/Cert.lean:683` |  |
| `Gate.safe` | `0x8d4b5d7e287ddf83c440a19b2dd6037f58723660`, the gate's immutable `safe` | `Gate/Guards.lean:34` | 41 |
| `Gate.watcherIn` | the address in slot 0 of the frame's own storage | `Gate/Guards.lean:37` | 44 |
| `Gate.setPausedSelector`, `vetoSelector`, `setWatcherSelector` | `0x5b95e0a6`, `0xb9180682`, `0x24f48bc5` | `Gate/Guards.lean:40` | 48 |
| `Board.ownerIn` | the address in slot 4 of the frame's own storage | `Board/Guards.lean:25` | 116 |
| `Board.guardianIn` | the low 20 bytes of slot 5 of the frame's own storage | `Board/Guards.lean:28` | 120 |
| `Board.setPausedSelector`, `setGuardianSelector`, `setOwnerSelector`, `postSelector` | `0x16c38b3c`, `0x8a0dac4a`, `0x13af4035`, `0xff6a51ce` | `Board/Guards.lean:31` | 124 |
| `Board.HashSlot` | a slot term of hash shape among the board's root write sites, evaluated on the frame's caller, address and calldata | `Board/Writes.lean:101` | 136 |
| `Board.hashShaped` | `keccak256(key ‖ base)`, possibly plus a constant, with every part known | `Board/Writes.lean:54` | 141 |
| `Executor.decisions` | `0xe6af592bd28ef095e5ba16af09efa03f7c5dee05`, the executor's immutable DecisionLog | `Executor/Guards.lean:26` | 230 |
| `Executor.ownerData` | calldata of `owner()`, `0x8da5cb5b` | `Executor/Guards.lean:29` | 233 |
| `Executor.guardianIn` | the low 20 bytes of slot 3 of the frame's own storage | `Executor/Guards.lean:32` | 236 |
| `Executor.vetoSelector`, `clearVetoSelector`, `setGuardianSelector`, `executeSelector` | `0x1d28dec7`, `0x24736a1d`, `0x8a0dac4a`, `0xfe0d94c1` | `Executor/Guards.lean:35` | 240 |
| `Executor.changeSlot` | `keccak256(id ‖ 7)`, the change's record | `Executor/Execute.lean:32` | 252 |
| `Executor.flagsWord` | the record's third word in the frame's own storage | `Executor/Execute.lean:35` | 255 |
| `Executor.etaOf`, `executedOf`, `vetoedOf` | its low 8 bytes, byte 8, byte 9 | `Executor/Execute.lean:39` | 259 |
| `Executor.markExecuted` | the word with byte 8 set to 1 and every other byte kept | `Executor/Marks.lean:36` | 318 |
| `Board.finalizeSelector` | `0x05261aea`, `finalize(uint256)` | `Board/Finalize.lean:9` | 424 |
| `Board.taskSlot` | `keccak256(id ‖ 11)`, the task's record | `Board/Finalize.lean:12` | 427 |
| `Board.statusOf` | byte 24 of the record's second word | `Board/Finalize.lean:473` | 430 |
| `Board.mask128`, `Board.addrMask` | the low 128 and the low 160 bits | `Board/Settle.lean:73`, `Board/Transfer.lean:392` | 414, 388 |
| `Board.PayOutcome`, `Board.acceptedOf`, `Board.ruledOf` | what a `CALL` of a settling `finalize` frame can be, given the payment flag and the record's second word; byte 25 of the record's second word; byte 18 of an appeal record | `Board/FinalizePay.lean:21`, `Board/FinalizeRuled.lean:331` | 517, 513, 564 |
| `Board.AppealOutcome` | what a `CALL` of an appealed task's `finalize` frame can be: the bond transfer to the appellant, or a settlement outcome for the flag and bounty read at a node of the frame's own run after it | `Board/FinalizeAppealed.lean:14` | 586 |
| `Board.BondOutcome` | where an appeal bond can go: the appellant, the task's slot 7 address, its poster or its slot 6 address, as stored, for the amount in the appeal record's third word | `Board/RuleWalk.lean:12` | 726 |
| `Board.ruleSelector`, `Board.ruleAppealSelector` | `0x311a6c56`, `0x2347d4d5`; `rule(uint256,uint256)` and `ruleAppeal(uint256,uint256)` | `Board/RulePays.lean:9`, `Board/AppealPays.lean:9` | 761, 782 |
| `Board.feeOf` | the fee of a payout: bits 160 to 175 of the fee-slot word `w` (basis points) times the bounty's low 16 bytes, over 10000 | `Board/PaySettle.lean:240` | 456 |
| `Board.stakingTarget`, `Board.ReleaseCall` | `0xb770…a7f1` masked to an address; a `CALL` whose target word is it | `Board/Settle.lean:451`, `:455` | 417, 420 |
| `Board.tokenWord`, `Board.TransferAt` | `0xc4ec…cdf2`; a `CALL` with no ether to that token whose input is `transfer(to, value)` | `Board/Transfer.lean:389`, `:400` | 385, 395 |
| `Board.proveVerdictSelector`, `Board.gradeWithVerdictSelector`, `Board.gradeSelector` | `0x67d33ecc`, `0x271c20ca`, `0x5c2b4fcf` | `Board/Verdict.lean:24`, `:25`, `:28` | 937 |
| `Board.ecrecoverAdr` | address 1, the ECRECOVER precompile | `Board/Verdict.lean:33` | 946 |
| `Board.recordSlot` | `keccak256(id ‖ 11)`, the task's record (the same slot as `taskSlot`) | `Board/Verdict.lean:36` | 949 |
| `Board.verdictSignerIn` | the low 20 bytes of slot 15 of the frame's own storage | `Board/Verdict.lean:39` | 952 |
| `Board.statementHashWord` | word 10 of the task's record in the frame's own storage | `Board/Verdict.lean:42` | 956 |
| `Board.answerWord` | the first 32 bytes of the precompile's reply, padded with zeros | `Board/Verdict.lean:47` | 960 |
| `Board.usedSlot` | `keccak256(decisionId ‖ 13)`, the decision's used flag | `Board/VerdictGrade.lean:18` | 963 |
| `Board.verifiedOf`, `Board.acceptedByteOf` | byte 1 of a word; byte 25 of a word | `Board/VerdictGrade.lean:21`, `:24` | 966, 969 |
| `Board.verdictTypehash`, `Board.domainTypehash`, `Board.nameHash`, `Board.versionHash` | the 32-byte constants the board pushes: the Keccak-256 hashes of `Verdict(uint256 taskId,address worker,bytes32 proofHash,bytes32 statementHash,bool accepted)`, `EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)`, `BrainChain TaskBoard` and `1` (stated, not computed in Lean) | `Board/VerdictDigest.lean:23`, `:29`, `:36`, `:42` | 1019, 1026, 1033, 1040 |
| `Board.domainSeparator` | `keccak256(domainTypehash ‖ nameHash ‖ versionHash ‖ chainid ‖ address(this))` | `Board/VerdictDigest.lean:49` | 1047 |
| `Board.acceptingVerdictHash`, `Board.acceptingVerdictDigest` | `keccak256(verdictTypehash ‖ id ‖ worker ‖ resultHash ‖ statementHash ‖ 1)`; `keccak256(0x1901 ‖ domainSeparator ‖ that hash)` | `Board/VerdictDigest.lean:54`, `:58` | 1053, 1059 |
| `Board.resultHashWord`, `Board.workerIdWord` | record word 4; record word 2, in the frame's own storage | `Board/VerdictDigest.lean:69`, `Board/VerdictWorker.lean:16` | 1066, 1071 |
| `CallReplies`, `FrameStaticReplies` | every `CALL` and `STATICCALL` the frame executes before a given node returns fewer than 2^200 bytes; every `STATICCALL` of the whole frame does | Blanc, `Blanc/Lift/RunReplies.lean` | |
| `RunNode`, `StaticReply`, `StaticStep` | a node of the frame's own run before a given node; a `STATICCALL` node of that run, its reply, and the callee's answer from that node's world; a lifted `STATICCALL` step and the callee's answer from the step's world | Blanc, `Blanc/Lift/RunReplies.lean` | |
| `StaticAnswered` | a successful static call with this calldata over this state, and its reply | Blanc, `Blanc/Lift/StaticCall.lean:34` | |
| `mapSlot` | `keccak256(key ‖ base)` | Blanc, `Blanc/Lift/MapSlot.lean:19` | |
| `Sevm.argWord`, `Sevm.selector` | calldata word `4 + 32k`; the first four calldata bytes | Blanc, `Blanc/CommonCore.lean:233`, `:222` | |
| `Exec.Deriv.successfulSstore?` | an `SSTORE` step of a frame, with its key and value | Blanc, `Blanc/ExecutionOccurrence.lean:413` | |
| `CoveredFork` | Prague, Osaka, BPO1 or BPO2 | Blanc, `Blanc/Semantics.lean:167` | |
