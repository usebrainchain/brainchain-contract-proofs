# Claims and where they are stated

Paths are in the patched Blanc tree at commit `9d3e577` (`work/blanc` after `./check.sh`), under `Blanc/Lift/BrainChain/`. The last column is the line in `lean/Claims.lean` where the exact statement is pinned. Names are in `Blanc.Lift.BrainChain`. The premises every theorem carries are listed in the README.

With every theorem below that has premises, `lean/Claims.lean` also pins two runs of the deployed bytes, walked step by step by the kernel: one in which all of the theorem's premises hold at once, and one in which they hold in the case it is about (a finalize or ruling that pays, a guarded call that succeeds, a write that happens). They follow the theorems in the file.

## GuardianGate (`Gate`)

| Claim | Lean name | Statement | Pin |
|---|---|---|---|
| A successful `setPaused(bool,string)` was called by the owners' account, or by the watcher with a nonzero `paused` word | `Gate.setPaused_requires_safe_or_watcher` | `Gate/Guards.lean:450` | 61 |
| A successful `setPaused(false, …)` was called by the owners' account | `Gate.unpause_requires_safe` | `Gate/Guards.lean:468` | 71 |
| A successful `veto(uint256,string)` was called by the owners' account or the watcher | `Gate.veto_requires_safe_or_watcher` | `Gate/Guards.lean:483` | 81 |
| A successful `setWatcher(address)` was called by the owners' account | `Gate.setWatcher_requires_safe` | `Gate/Guards.lean:499` | 90 |
| Every `SSTORE` a gate frame executes writes slot 0, in a `setWatcher` call by the owners' account | `Gate.storage_writes` | `Gate/Writes.lean:33` | 99 |
| The certificate checks against the 1,480 deployed bytes | `Gate.cert_check` | `Gate/Check.lean:87` | 55 |
| Its jump destinations check against the deployed bytes | `Gate.jumps_ok` | `Gate/Jumps.lean:10` | 58 |

## TaskBoard (`Board`)

"Every reply the frame received" below means every reply to the frame's own `CALL`s and `STATICCALL`s on its path before the `CALL` in question. "Every step it runs replies" means every `CALL` or `STATICCALL` step of the run the lemma is given. Either bound is shorter than 2^200 bytes, which the EVM's gas rule guarantees for any real run and the model does not track.

| Claim | Lean name | Statement | Pin |
|---|---|---|---|
| A successful `setPaused(bool)` was called by the guardian or the owner | `Board.setPaused_requires_guardian_or_owner` | `Board/Guards.lean:360` | 151 |
| A successful `setGuardian(address)` was called by the owner | `Board.setGuardian_requires_owner` | `Board/Guards.lean:376` | 160 |
| A successful `setOwner(address)` was called by the owner | `Board.setOwner_requires_owner` | `Board/Guards.lean:392` | 169 |
| Every `SSTORE` to slot 5 a board frame executes is in `setPaused`, `setGuardian` or `post`, or at a Keccak-addressed slot the call computed as 5 | `Board.pausedWord_writes` | `Board/Writes.lean:90` | 178 |
| The safe-transfer helper's only external instruction is a `CALL`, without ether, to the token word it was given, whose input is `transfer(to, value)` for the recipient and amount it was given, for any free pointer in range (a supporting lemma for the payment theorems) | `Board.safeTransfer_call` | `Board/Transfer.lean:409` | 359 |
| In a settlement with a zero payment flag, every `CALL` the run executes is the release call to the staking contract or `transfer(poster, bounty)` on the payment token, where the poster is the low 20 bytes of the record's first word as stored at the call and the bounty is the low 16 bytes of the record's second word as stored when the settlement started; premise: free pointer below 2^160 at entry (a supporting lemma for the refund theorem) | `Board.settle_refund` | `Board/Settle.lean:568` | 372 |
| In a `finalize(id)` frame whose task is stored as Open, Hired or Submitted (status 1, 2 or 3), every `CALL` the frame executes is the release call to the staking contract or `transfer(poster, bounty)` on the payment token, where the poster is the record's first word as stored at the call (low 20 bytes) and the bounty is the low 16 bytes of the record's second word as stored when `finalize` started; premise: the record's second word is not slot 0, the slot the reentrancy guard writes | `Board.finalize_refunds_poster` | `Board/Finalize.lean:342` | 408 |
| When the safe-transfer helper returns, the free pointer it leaves is at least 96 and at most 2^201 above the one it started with, and the memory still reads as an image with that pointer at 0x40; premise: every step it runs replies with fewer than 2^200 bytes (a supporting lemma for the payout theorems) | `Board.safeTransfer_returned` | `Board/Pay.lean:162` | 435 |
| In a settlement with a nonzero payment flag, every `CALL` the run executes is the release call to the staking contract, the fee transfer (`feeOf w bounty` to the fee slot's address, as stored at the call) or the payee transfer (the bounty less that fee to the payee slot's address, as stored at the call), for some fee-slot word `w`; the bounty is the low 16 bytes of the record's second word as stored when the settlement started; premises: every step it runs replies with fewer than 2^200 bytes, free pointer below 2^160 at entry (a supporting lemma for the payout theorems) | `Board.settle_pay` | `Board/PaySettle.lean:476` | 449 |
| In a `finalize(id)` frame whose task is stored as Graded (status 4), every `CALL` the frame executes is the release call to the staking contract, the refund `transfer(poster, bounty)` (when the stored accepted flag, byte 25 of the record's second word, is zero), or the fee and payee transfers of `settle_pay` (when it is not); premises as for the refund theorem, plus that every reply the frame received is shorter than 2^200 bytes | `Board.finalize_pays_graded` | `Board/FinalizePay.lean:78` | 488 |
| The same for a task stored as Disputed (status 5) | `Board.finalize_pays_disputed` | `Board/FinalizePay.lean:337` | 505 |
| The same for a task stored as Ruled (status 8), with the payment flag read from byte 18 of the appeal record at `keccak256(id ‖ 11)`, and the release call that follows the settlement included; extra premise: that record's slot is not slot 0 | `Board.finalize_pays_ruled` | `Board/FinalizeRuled.lean:328` | 526 |
| For a bond payout entered with a zero first argument, every `CALL` the run executes is `transfer(appellant, bond)` on the payment token, the appellant being the low 20 bytes of the appeal record's second word and the bond the low 16 bytes of its third, both as stored at the call; premises: free pointer in range (a supporting lemma for the appealed-task theorem) | `Board.bond114_call` | `Board/Bond.lean:119` | 554 |
| In a `finalize(id)` frame whose task is stored as Appealed (status 9), every `CALL` the frame executes is `transfer(appellant, bond)` on the payment token (the appeal bond, read from the appeal record at `keccak256(id ‖ 11)` as stored at the call), or a call of the settlement: the release, the refund, or the fee and payee transfers, for the ruling flag and bounty as the board's storage held them at a node of the frame's own run before the call; premises as for the graded theorem; those two values are not claimed to equal what `finalize` started with | `Board.finalize_pays_appealed` | `Board/FinalizeAppealed.lean:24` | 568 |
| In a `finalize(id)` frame whose task is stored as Paid or Refunded (status 6 or 7), no node on the frame's path is an external instruction: no `CALL`, `STATICCALL` or other call, since `finalize` reverts there; premise: the record's second word is not slot 0 | `Board.finalize_never_calls_status6`, `Board.finalize_never_calls_status7` | `Board/FinalizeSettled.lean:558`, `:585` | 901, 914 |
| **A task is paid only on acceptance.** For a `finalize(id)` frame whose task is stored in any status from 1 to 9, every `CALL` the frame executes is, by the stored status: for 1 to 3 the release or the refund to the poster; for 4 and 5 the release, the refund when the stored accepted flag is zero, or the fee and payee transfers when it is not; for 8 the same on the stored ruling flag; for 9 the appeal bond's transfer to the appellant or a settlement call as in the appealed-task theorem; for 6 and 7 there is none. Premises: the usual frame ones, the stored record slots not slot 0, and every reply the frame received shorter than 2^200 bytes | `Board.finalize_pays_on_acceptance` | `Board/FinalizeAll.lean:15` | 612 |
| The ruling check the board makes before applying a ruling (three `STATICCALL`s to the DecisionLog) reaches no external instruction other than a `STATICCALL`, whatever the replies | `Board.req148_inside` | `Board/Ruling.lean:108` | 678 |
| When the ruling check returns, the memory reads as an image with a free pointer `q` at least 96 and at most 2^203 above the start, a result word is on the stack, and only the board's storage changed; premises: every step it runs replies with fewer than 2^200 bytes, the free pointer starts below 2^239; the decoded words are not tracked | `Board.req148_returned` | `Board/Ruling.lean:520` | 664 |
| For an appeal bond payout (entry 114) entered with any first argument, every `CALL` the run executes is `transfer(r, bond)` on the payment token for one of four recipients as the board stored them (the appellant, the task's slot 7 address, the task's poster, the task's slot 6 address) and the bond the low 16 bytes of the appeal record's third word; storage is unchanged up to the call | `Board.bond114_gen_call` | `Board/RuleWalk.lean:48` | 692 |
| When that payout returns, the free pointer is at least 96 and at most 2^201 above the one it started with, and the memory reads as an image with it; premise: every step it runs replies with fewer than 2^200 bytes | `Board.bond114_gen_returned` | `Board/RuleWalk.lean:184` | 705 |
| **A ruling pays only as its flag allows.** In a `rule(id, decisionId)` frame, every `CALL` the frame executes, whether or not it later succeeds, is the staking release, the refund to the poster, or the fee and payee transfers of the task, for a payment flag that is the task's accepted flag as stored at a node of the frame's run, or 0, or 1, and the bounty as stored at a node of the run; premise: every reply the frame received is shorter than 2^200 bytes. What the DecisionLog returned is not tracked, and neither is the history of the stored words | `Board.rule_pays_on_ruling` | `Board/RulePays.lean:23` | 722 |
| **An appealed ruling pays only as its flag allows.** In a `ruleAppeal(id, decisionId)` frame, every `CALL` the frame executes is the appeal bond's transfer (the amount the low 16 bytes of the appeal record's third word, to one of the four recipients above) or a settlement of the task for a flag that is the appeal record's ruled flag as stored at a node of the run, or 0, or 1; same premise and same limits | `Board.ruleAppeal_pays_on_ruling` | `Board/AppealPays.lean:24` | 743 |
| When the ruling check returns, its three `STATICCALL`s to the DecisionLog (`0x53e0…59f0`) were successful and answered: `brain()` (`0xf956d3af`) with a word whose address bytes are the caller's, `get(decisionId)` (`0x9507d39a` and the decision id) with a record of at least 192 bytes, and the confirmation read `latestOf` (`0x5396f4e8`, with some subject word and the kind word the check was entered with, 3 for Ruling in a `rule` frame) with a first word equal to the decision id. The record's answer word (word 3) and confidence word (word 4) are in the returned memory at the struct the check returns, as the log sent them; premises as for `req148_returned` | `Board.req148F_returned` | `Board/RulingLog.lean:16` | 794 |
| **A ruling pays only as the DecisionLog's record says.** In a `rule(id, decisionId)` frame, every `CALL` the frame executes is the staking release, the refund to the poster, or the fee and payee transfers of the task, for a flag that is a function of the record the DecisionLog returned: below the task's confidence threshold (slot 7, bits 208 to 223) the task's accepted flag stands, at or above it the flag is 1 exactly when the record's answer word is 1 (`RulingFlag`). Before the call, the frame made the three successful reads above, at nodes of its own run. Premise: every reply the frame received is shorter than 2^200 bytes. Not claimed: the bounty beyond "as stored at a node of the run", the history of the stored words, the record's subject and kind words | `Board.rule_pays_on_ruling_by_log` | `Board/RulePaysLog.lean:307` | 816 |
| **An appealed ruling pays only as the DecisionLog's second record says.** In a `ruleAppeal(id, decisionId)` frame, every `CALL` the frame executes is either the appeal bond's transfer (one of four stored addresses, as before) or a settlement whose flag is a function of the second record (`AppealFlag`): the standing ruling's flag, reversed exactly when the confidence reaches the threshold and the answer word and the standing flag disagree. The same three successful reads and the same premise. The bond's recipient is not tied to the record | `Board.ruleAppeal_pays_on_ruling_by_log` | `Board/AppealLog.lean:410` | 859 |
| The certificate checks against the 17,313 deployed bytes | `Board.cert_check` | `Board/Check.lean:41` | 145 |
| Its jump destinations check against the deployed bytes | `Board.jumps_ok` | `Board/Jumps.lean:10` | 148 |

`lean/Claims.lean` also pins `Board.runFree_replies_refuted` (`Board/Premises.lean:48`, pin 890): in any frame of nonzero call depth, the reply bound taken over every possible run of a `CALL` or `STATICCALL`, rather than over the frame's own replies, is false. And it keeps `Board.finalize_no_call_status6` and `Board.finalize_no_call_status7` (pins 584 and 598), weaker forms of the status 6 and 7 theorems above.

## DecisionExecutor (`Executor`)

| Claim | Lean name | Statement | Pin |
|---|---|---|---|
| A successful `veto(uint256)` was called by the guardian | `Executor.veto_requires_guardian` | `Executor/Guards.lean:751` | 239 |
| A successful `clearVeto(address,bytes4)` asked the DecisionLog `owner()` and got the caller's address | `Executor.clearVeto_requires_admin` | `Executor/Guards.lean:769` | 248 |
| A successful `setGuardian(address)` asked the DecisionLog `owner()` and got the caller's address | `Executor.setGuardian_requires_admin` | `Executor/Guards.lean:788` | 258 |
| A successful `execute(id)` found the change's `executed` and `vetoed` flags clear and the time inside `[eta, eta + 14 days]` | `Executor.execute_requires_open_change` | `Executor/Execute.lean:270` | 268 |
| Every external instruction an `execute(id)` frame executes is a `CALL`, over storage in which the change's record word is already `markExecuted` of the starting word | `Executor.execute_marks_before_call` | `Executor/Marks.lean:139` | 287 |
| The certificate checks against the 10,011 deployed bytes | `Executor.cert_check` | `Executor/Check.lean:33` | 233 |
| Its jump destinations check against the deployed bytes | `Executor.jumps_ok` | `Executor/Jumps.lean:10` | 236 |

## Definitions the statements unfold to

| Name | Meaning | Definition | Pin |
|---|---|---|---|
| `Gate.code`, `Board.code`, `Executor.code` | the certified bytes | `Gate/Cert.lean:11`, `Board/Cert.lean:1109`, `Executor/Cert.lean:646` | |
| `Gate.safe` | `0xdfefbdbf680568e8dc44abbbd657c0701964cc8c`, the gate's immutable `safe` | `Gate/Guards.lean:34` | 39 |
| `Gate.watcherIn` | the address in slot 0 of the frame's own storage | `Gate/Guards.lean:37` | 42 |
| `Gate.setPausedSelector`, `vetoSelector`, `setWatcherSelector` | `0x5b95e0a6`, `0xb9180682`, `0x24f48bc5` | `Gate/Guards.lean:40`, `:43`, `:46` | 46, 49, 52 |
| `Board.ownerIn` | the address in slot 4 of the frame's own storage | `Board/Guards.lean:25` | 114 |
| `Board.guardianIn` | the low 20 bytes of slot 5 of the frame's own storage | `Board/Guards.lean:28` | 118 |
| `Board.setPausedSelector`, `setGuardianSelector`, `setOwnerSelector`, `postSelector` | `0x16c38b3c`, `0x8a0dac4a`, `0x13af4035`, `0xff6a51ce` | `Board/Guards.lean:31`, `:34`, `:37`, `Board/Writes.lean:26` | 122, 125, 128, 131 |
| `Board.HashSlot` | a slot term of hash shape among the board's root write sites, evaluated on the frame's caller, address and calldata | `Board/Writes.lean:82` | 134 |
| `Board.hashShaped` | `keccak256(key ‖ base)`, possibly plus a constant, with every part known | `Board/Writes.lean:37` | 139 |
| `Executor.decisions` | `0x53e0137e45c8bac1018802ad36060cdda3b159f0`, the executor's immutable DecisionLog | `Executor/Guards.lean:27` | 195 |
| `Executor.ownerData` | calldata of `owner()`, `0x8da5cb5b` | `Executor/Guards.lean:30` | 198 |
| `Executor.guardianIn` | the low 20 bytes of slot 3 of the frame's own storage | `Executor/Guards.lean:33` | 201 |
| `Executor.vetoSelector`, `clearVetoSelector`, `setGuardianSelector`, `executeSelector` | `0x1d28dec7`, `0x24736a1d`, `0x8a0dac4a`, `0xfe0d94c1` | `Executor/Guards.lean:36`, `:39`, `:42`, `Executor/Execute.lean:29` | 205, 208, 211, 214 |
| `Executor.changeSlot` | `keccak256(id ‖ 7)`, the change's record | `Executor/Execute.lean:32` | 217 |
| `Executor.flagsWord` | the record's third word in the frame's own storage | `Executor/Execute.lean:35` | 220 |
| `Executor.etaOf`, `executedOf`, `vetoedOf` | its low 8 bytes, byte 8, byte 9 | `Executor/Execute.lean:39`, `:42`, `:45` | 224, 227, 230 |
| `Executor.markExecuted` | the word with byte 8 set to 1 and every other byte kept | `Executor/Marks.lean:25` | 283 |
| `RunReplies.CallReplies` | every reply to a `CALL` or `STATICCALL` node on the frame's path from `R` to `N` is shorter than 2^200 bytes | `Blanc/Lift/RunReplies.lean:36` | 309 |
| `RunReplies.RunNode`, `RunReplies.StaticReply`, `RunReplies.StaticStep` | a node of the frame's path between two others; a successful `STATICCALL` node of that path with its calldata and reply; the same for a step of a lemma's run | `Blanc/Lift/RunReplies.lean:175`, `:192`, `:185` | 316, 320, 327 |
| `Board.finalizeSelector` | `0x05261aea`, `finalize(uint256)` | `Board/Finalize.lean:9` | 398 |
| `Board.taskSlot` | `keccak256(id ‖ 10)`, the task's record | `Board/Finalize.lean:12` | 401 |
| `Board.statusOf` | byte 24 of the record's second word | `Board/Finalize.lean:338` | 404 |
| `Board.mask128`, `Board.addrMask` | the low 128 and the low 160 bits | `Board/Settle.lean:73`, `Board/Transfer.lean:392` | 388, 346 |
| `Board.PayOutcome`, `Board.acceptedOf`, `Board.ruledOf` | what a `CALL` of a settlement can be, given the payment flag and the record's second word; byte 25 of the record's second word; byte 18 of an appeal record | `Board/FinalizePay.lean:21`, `:15`, `Board/FinalizeRuled.lean:323` | 475, 471, 522 |
| `Board.AppealOutcome` | what a `CALL` of an appealed task's `finalize` frame can be: the bond transfer to the appellant, or a settlement outcome for the flag and bounty stored at a node of the run | `Board/FinalizeAppealed.lean:14` | 544 |
| `Board.BondOutcome` | where an appeal bond can go: the appellant, the task's slot 7 address, its poster or its slot 6 address, as stored, for the amount in the appeal record's third word | `Board/RuleWalk.lean:12` | 684 |
| `Board.ruleSelector`, `Board.ruleAppealSelector` | `0x311a6c56`, `0x2347d4d5`; `rule(uint256,uint256)` and `ruleAppeal(uint256,uint256)` | `Board/RulePays.lean:9`, `Board/AppealPays.lean:9` | 719, 740 |
| `Board.feeOf` | the fee of a payout: bits 160 to 175 of the fee-slot word `w` (basis points) times the bounty's low 16 bytes, over 10000 | `Board/PaySettle.lean:240` | 430 |
| `Board.decisionLogAdr`, `Board.logWordAt` | `0x53e0…59f0`, the DecisionLog the board fixes in its bytes; word `k` of a reply | `Board/TailLog.lean:29`, `:32` | 771, 774 |
| `Board.confidenceOf`, `Board.thresholdOf` | the low 2 bytes of the record's confidence word; bits 208 to 223 of the task's slot 7 word | `Board/RulePaysLog.lean:11`, `:14` | 777, 780 |
| `Board.RulingFlag`, `Board.AppealFlag`, `Board.flipOf` | the payment flag of a ruling and of an appeal ruling as a function of the record; whether the record's answer disagrees with the standing flag | `Board/RulePaysLog.lean:20`, `Board/AppealLog.lean:19`, `:11` | 784, 844, 839 |
| `Board.stakingTarget`, `Board.ReleaseCall` | `0x1fd8…0ff0` masked to an address; a `CALL` whose target word is it | `Board/Settle.lean:451`, `:455` | 391, 394 |
| `Board.tokenWord`, `Board.TransferAt` | `0x8ebf…c451`; a `CALL` with no ether to that token whose input is `transfer(to, value)` | `Board/Transfer.lean:389`, `:400` | 343, 353 |
| `StaticAnswered` | a successful static call with this calldata over this state, and its reply | Blanc, `Blanc/Lift/StaticCall.lean:34` | |
| `mapSlot` | `keccak256(key ‖ base)` | Blanc, `Blanc/Lift/MapSlot.lean:19` | |
| `Sevm.argWord`, `Sevm.selector` | calldata word `4 + 32k`; the first four calldata bytes | Blanc, `Blanc/CommonCore.lean:233`, `:222` | |
| `Exec.Deriv.successfulSstore?` | an `SSTORE` step of a frame, with its key and value | Blanc, `Blanc/ExecutionOccurrence.lean:413` | |
| `CoveredFork` | Prague, Osaka, BPO1 or BPO2 | Blanc, `Blanc/Semantics.lean:167` | |
