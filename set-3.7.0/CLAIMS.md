# Contract set 3.7.0: claims and where they are stated

Contract set 3.7.0: the GuardianGate, TaskBoard and DecisionExecutor of the set, and its DecisionLog. Until the set is deployed on BrainChain mainnet the proofs are checked against its BrainChain testnet deployment (chain 274630), whose addresses and bytes are in `set.sh` and `onchain/`; `README.md` in this directory says what changes for the mainnet deployment.

Every 3.6.0 theorem has a 3.7.0 counterpart with the same name and the same statement, read against the new bytes. The statements differ from the 3.6.0 ones only where the contracts do: the board's task records moved from mapping slot 10 to 11 and its appeal records from 11 to 12 (a field was added before them), and the immutables (the owners' account in the gate, the DecisionLog, the payment token and the staking contract in the board and the executor) are the set's own. Supporting lemmas keep their 3.6.0 names, which carry 3.6.0 entry numbers (`bond114_call` is entry 121 of the 3.7.0 board, `req148F_returned` entry 159, `add109_returned` entry 141); their documentation gives the 3.7.0 numbers.

Paths are in the patched Blanc tree at commit `ee54937` (`work/blanc` after `SET=3.7.0 ./check.sh`), under `Blanc/Lift/BrainChain/V370/`, except the DecisionLog's, which are under `Blanc/Lift/BrainChain/Log/`. The last column is the line in `set-3.7.0/lean/Claims.lean` where the exact statement is pinned. Names are in `Blanc.Lift.BrainChain.V370` (the DecisionLog's in `Blanc.Lift.BrainChain`). The premises every theorem carries are the 3.6.0 ones, listed in the repository's README.

## What the 3.7.0 board changes under the proofs

- **Windows held while paused.** `finalize`, `rule` and `ruleAppeal` now compute when a window closes with `_closes` (entry 116), which reads the board's paused time (`_pausedTime`, entry 127, slots 5 and 6) and the task's `pausedBefore` (record word 9). The walks call it through `closes116_returned` (`Board/Finalize.lean`): a returning run leaves one word and every storage slot reads as before. The settlement theorems' statements are unchanged.
- **Slash only on a confident ruling.** After a ruling's settlement the board now checks the ruling's `confident` flag before the worker's dispute flag and the staking call (entry 58, `conf58` in `Board/FinalizeRuled.lean`). The statements already allowed a call to the staking contract there; they are unchanged.
- **A ruling's record reads the paused time.** `rule` stores `pausedBefore` when it records a ruling; that path makes no external call, now through entries 127, 122 and 123 as well.

## GuardianGate (`Gate`)

| Claim | Lean name | Statement | Pin |
|---|---|---|---|
| A successful `setPaused(bool,string)` was called by the owners' account, or by the watcher with a nonzero `paused` word | `Gate.setPaused_requires_safe_or_watcher` | `Gate/Guards.lean:450` | 57 |
| A successful `setPaused(false, …)` was called by the owners' account | `Gate.unpause_requires_safe` | `Gate/Guards.lean:468` | 67 |
| A successful `veto(uint256,string)` was called by the owners' account or the watcher | `Gate.veto_requires_safe_or_watcher` | `Gate/Guards.lean:483` | 77 |
| A successful `setWatcher(address)` was called by the owners' account | `Gate.setWatcher_requires_safe` | `Gate/Guards.lean:499` | 86 |
| Every `SSTORE` a gate frame executes writes slot 0, in a `setWatcher` call by the owners' account | `Gate.storage_writes` | `Gate/Writes.lean:33` | 95 |
| The certificate checks against the 1,480 deployed bytes | `Gate.cert_check` | `Gate/Check.lean:87` | 51 |
| Its jump destinations check against the deployed bytes | `Gate.jumps_ok` | `Gate/Jumps.lean:10` | 54 |

## TaskBoard (`Board`)

| Claim | Lean name | Statement | Pin |
|---|---|---|---|
| A successful `setPaused(bool)` was called by the guardian or the owner | `Board.setPaused_requires_guardian_or_owner` | `Board/Guards.lean:360` | 147 |
| A successful `setGuardian(address)` was called by the owner | `Board.setGuardian_requires_owner` | `Board/Guards.lean:376` | 156 |
| A successful `setOwner(address)` was called by the owner | `Board.setOwner_requires_owner` | `Board/Guards.lean:392` | 165 |
| Every `SSTORE` to slot 5 a board frame executes is in `setPaused`, `setGuardian` or `post`, or at a Keccak-addressed slot the call computed as 5 | `Board.pausedWord_writes` | `Board/Writes.lean:90` | 174 |
| The safe-transfer helper's only external instruction is a `CALL`, without ether, to the token word it was given, whose input is `transfer(to, value)` for the recipient and amount it was given, for any free pointer in range (a supporting lemma for the payment theorems) | `Board.safeTransfer_call` | `Board/Transfer.lean:409` | 320 |
| In a `finalize(id)` frame whose task is stored as Open, Hired or Submitted (status 1, 2 or 3), every `CALL` any run of it executes is the release call to the staking contract or `transfer(poster, bounty)` on the payment token, where the poster is the record's first word as stored at the call (low 20 bytes) and the bounty is the low 16 bytes of the record's second word as stored when `finalize` started; premise: the record's second word is not slot 0, the slot the reentrancy guard writes | `Board.finalize_refunds_poster` | `Board/Finalize.lean:477` | 353 |
| When the safe-transfer helper returns, the free pointer it leaves is at least 96 and at most 2^201 above the one it started with, and the memory still reads as an image with that pointer at 0x40; premise: every reply to a `CALL` of the frame is shorter than 2^200 bytes, which the EVM's gas rule guarantees and the model does not (a supporting lemma for the payout theorems) | `Board.safeTransfer_returned` | `Board/Pay.lean:162` | 380 |
| In a settlement with a nonzero payment flag, every `CALL` any run executes is the release call to the staking contract, the fee transfer (`feeOf w bounty` to the fee slot's address, as stored at the call) or the payee transfer (the bounty less that fee to the payee slot's address, as stored at the call), for some fee-slot word `w`; the bounty is the low 16 bytes of the record's second word as stored when the settlement started; premises: replies shorter than 2^200 bytes, free pointer below 2^160 at entry (a supporting lemma for the payout theorems) | `Board.settle_pay` | `Board/PaySettle.lean:476` | 394 |
| In a `finalize(id)` frame whose task is stored as Graded (status 4), every `CALL` any run of it executes is the release call to the staking contract, the refund `transfer(poster, bounty)` (when the stored accepted flag, byte 25 of the record's second word, is zero), or the fee and payee transfers of `settle_pay` (when it is not); premises as for the refund theorem, plus that no reply to a `CALL` or `STATICCALL` is 2^200 bytes or longer | `Board.finalize_pays_graded` | `Board/FinalizePay.lean:77` | 433 |
| The same for a task stored as Disputed (status 5) | `Board.finalize_pays_disputed` | `Board/FinalizePay.lean:337` | 451 |
| The same for a task stored as Ruled (status 8), with the payment flag read from byte 18 of the appeal record at `keccak256(id ‖ 12)`, and the release call that follows the settlement included; extra premise: that record's slot is not slot 0 | `Board.finalize_pays_ruled` | `Board/FinalizeRuled.lean:348` | 473 |
| For a bond payout entered with a zero first argument, every `CALL` the run executes is `transfer(appellant, bond)` on the payment token, the appellant being the low 20 bytes of the appeal record's second word and the bond the low 16 bytes of its third, both as stored at the call; premises: free pointer in range (a supporting lemma for the appealed-task theorem) | `Board.bond114_call` | `Board/Bond.lean:119` | 500 |
| In a `finalize(id)` frame whose task is stored as Appealed (status 9), every `CALL` any run of it executes is `transfer(appellant, bond)` on the payment token (the appeal bond, read from the appeal record at `keccak256(id ‖ 12)` as stored at the call), or a call of the settlement: the release, the refund, or the fee and payee transfers, for the ruling flag and bounty as the board's storage held them when the settlement began; premises as for the ruled theorem except the slot premise; those two values are not claimed to equal what `finalize` started with | `Board.finalize_pays_appealed` | `Board/FinalizeAppealed.lean:20` | 514 |
| In a `finalize(id)` frame whose task is stored as Paid or Refunded (status 6 or 7), no run reaches a `CALL` | `Board.finalize_no_call_status6`, `Board.finalize_no_call_status7` | `Board/FinalizeSettled.lean:9` | 531, 545 |
| **A task is paid only on acceptance.** For a `finalize(id)` frame whose task is stored in any status from 1 to 9, every `CALL` any run of it executes is, by the stored status: for 1 to 3 the release or the refund to the poster; for 4 and 5 the release, the refund when the stored accepted flag is zero, or the fee and payee transfers when it is not; for 8 the same on the stored ruling flag; for 9 the appeal bond's transfer to the appellant or a settlement call as in the appealed-task theorem; for 6 and 7 there is none. Premises: the usual frame ones, the stored record slots not slot 0, and no reply to a `CALL` or `STATICCALL` of the frame 2^200 bytes or longer | `Board.finalize_pays_on_acceptance` | `Board/FinalizeAll.lean:14` | 559 |
| The ruling check the board makes before applying a ruling (three `STATICCALL`s to the DecisionLog) reaches no external instruction other than a `STATICCALL`, whatever the replies | `Board.req148_inside` | `Board/Ruling.lean:108` | 626 |
| When the ruling check returns, the memory reads as an image with a free pointer `q` at least 96 and at most 2^203 above the start, a result word is on the stack, and only the board's storage changed; premises: every reply to a `STATICCALL` is shorter than 2^200 bytes, the free pointer starts below 2^239; the decoded words are not tracked | `Board.req148_returned` | `Board/Ruling.lean:520` | 612 |
| For an appeal bond payout (entry 121) entered with any first argument, every `CALL` any run executes is `transfer(r, bond)` on the payment token for one of four recipients as the board stored them (the appellant, the task's slot 7 address, the task's poster, the task's slot 6 address) and the bond the low 16 bytes of the appeal record's third word; storage is unchanged up to the call | `Board.bond114_gen_call`, `Board.bond114_gen_returned` | `Board/RuleWalk.lean:47` | 640, 653 |
| **A ruling pays only as its flag allows.** In a `rule(id, decisionId)` frame at `pc = 0`, every `CALL` any run executes (prefix reach, no success premise) is the staking release, the refund to the poster, or the fee and payee transfers of the task, for a payment flag that is the task's accepted flag as the board read it, or 0, or 1, and the bounty as the board stored it when the settlement began; premises: every reply to a `CALL` or `STATICCALL` is shorter than 2^200 bytes. What the DecisionLog returned is not tracked, and neither is the history of the stored words | `Board.rule_pays_on_ruling` | `Board/RulePays.lean:20` | 670 |
| **An appealed ruling pays only as its flag allows.** In a `ruleAppeal(id, decisionId)` frame at `pc = 0`, every `CALL` any run executes is the appeal bond's transfer (the amount the low 16 bytes of the appeal record's third word, to one of the four recipients above) or a settlement of the task for a flag that is the appeal record's ruled flag as the board read it, or 0, or 1, with the bounty as stored when the settlement began; same premises and same limits | `Board.ruleAppeal_pays_on_ruling` | `Board/AppealPays.lean:21` | 690 |
| When the ruling check returns, its three `STATICCALL`s to the DecisionLog (`0x3814…3b86`) were successful and answered: `brain()` (`0xf956d3af`) with a word whose address bytes are the caller's, `get(decisionId)` (`0x9507d39a` and the decision id) with a record of at least 192 bytes, and the confirmation read `latestOf` (`0x5396f4e8`, the record's subject word and the Ruling kind 3) with a first word equal to the decision id. The record's answer word (word 3) and confidence word (word 4) are in the returned memory at the struct the check returns, as the log sent them; memory facts are carried through the decoders as a list of byte windows | `Board.req148F_returned` | `Board/RulingLog.lean:15` | 738 |
| **A ruling pays only as the DecisionLog's record says.** In a `rule(id, decisionId)` frame at `pc = 0`, every `CALL` any run executes (prefix reach, no success premise) is the staking release, the refund to the poster, or the fee and payee transfers of the task, for a flag that is a function of the record the DecisionLog returned: below the task's confidence threshold (slot 7, bits 208 to 223) the task's accepted flag stands, at or above it the flag is 1 exactly when the record's answer word is 1 (`RulingFlag`). The run made the three successful reads above. Not claimed: the bounty beyond "as stored when the settlement began", the history of the stored words, the record's subject and kind words | `Board.rule_pays_on_ruling_by_log` | `Board/RulePaysLog.lean:299` | 760 |
| **An appealed ruling pays only as the DecisionLog's second record says.** In a `ruleAppeal(id, decisionId)` frame at `pc = 0`, every `CALL` any run executes is either the appeal bond's transfer (one of four stored addresses, as before) or a settlement whose flag is a function of the second record (`AppealFlag`): the standing ruling's flag, reversed exactly when the confidence reaches the threshold and the answer word and the standing flag disagree. The same three successful reads. The bond's recipient is not tied to the record | `Board.ruleAppeal_pays_on_ruling_by_log` | `Board/AppealLog.lean:399` | 803 |
| The certificate checks against the 18,382 deployed bytes | `Board.cert_check` | `Board/Check.lean:44` | 141 |
| Its jump destinations check against the deployed bytes | `Board.jumps_ok` | `Board/Jumps.lean:10` | 144 |

## DecisionExecutor (`Executor`)

| Claim | Lean name | Statement | Pin |
|---|---|---|---|
| A successful `veto(uint256)` was called by the guardian | `Executor.veto_requires_guardian` | `Executor/Guards.lean:750` | 235 |
| A successful `clearVeto(address,bytes4)` asked the DecisionLog `owner()` and got the caller's address | `Executor.clearVeto_requires_admin` | `Executor/Guards.lean:768` | 244 |
| A successful `setGuardian(address)` asked the DecisionLog `owner()` and got the caller's address | `Executor.setGuardian_requires_admin` | `Executor/Guards.lean:787` | 254 |
| A successful `execute(id)` found the change's `executed` and `vetoed` flags clear and the time inside `[eta, eta + 14 days]` | `Executor.execute_requires_open_change` | `Executor/Execute.lean:270` | 264 |
| Every external instruction an `execute(id)` frame executes is a `CALL`, over storage in which the change's record word is already `markExecuted` of the starting word | `Executor.execute_marks_before_call` | `Executor/Marks.lean:139` | 283 |
| The certificate checks against the 10,011 deployed bytes | `Executor.cert_check` | `Executor/Check.lean:33` | 229 |
| Its jump destinations check against the deployed bytes | `Executor.jumps_ok` | `Executor/Jumps.lean:10` | 232 |

## DecisionLog (`Log`)

BrainChain testnet (chain 274630), `0x38143da17afAE4C994427744315348c904913B86`, 6,161 bytes, sha256 `9be40336fa099c9a7be8a6759878540e8f3661777a1783d00c2723ce9df8f76f`. Paths are in the patched tree at commit `ee54937`.

| Claim | Lean name | Statement | Pin |
|---|---|---|---|
| A successful `record(…)` ran with the attestation verifier (slot 6) zero, or with the block time at most `attestedAt + maxAttestationAge` (bytes 0 to 7 and 8 to 15 of slot 12); nothing is assumed about the caller | `Log.record_requires_fresh_attestation` | `Log/Guards.lean:523` | 891 |
| A successful `setMaxAttestationAge(uint64)` was called by the owner (slot 0), with an age from 21,600 to 604,800 seconds | `Log.setMaxAttestationAge_requires_owner_in_bounds` | `Log/Guards.lean:543` | 902 |
| Every `SSTORE` to slot 12 a DecisionLog frame executes is in a call to `setMaxAttestationAge`, `setBrain`, `attestBrain` or `record`, or at a Keccak slot the call computed as 12 | `Log.freshWord_writes` | `Log/Writes.lean:97` | 913 |
| The certificate checks against the 6,161 deployed bytes | `Log.cert_check` | `Log/Check.lean:27` | 885 |
| Its jump destinations check against the deployed bytes | `Log.jumps_ok` | `Log/Jumps.lean:10` | 888 |

| Name | Meaning | Definition | Pin |
|---|---|---|---|
| `Log.ownerIn`, `Log.attestationIn` | the low 20 bytes of slot 0 and of slot 6 of the frame's starting storage | `Log/Guards.lean:36`, `:39` | 836, 840 |
| `Log.freshWord`, `Log.attestedAtIn`, `Log.maxAttestationAgeIn` | slot 12; its value modulo 2^64; its value divided by 2^64, modulo 2^64 | `Log/Guards.lean:42`, `:45`, `:48` | 844, 847, 851 |
| `Log.minAttestationAge`, `Log.maxAttestationAgeBound` | 21,600 and 604,800 | `Log/Guards.lean:57`, `:60` | 867, 870 |
| `Log.recordSelector`, `Log.setMaxAttestationAgeSelector`, `Log.setBrainSelector`, `Log.attestBrainSelector` | `0x80350e4d`, `0xe37e71d4`, `0xb0d177ca`, `0x19ffc669` | `Log/Guards.lean`, `Log/Writes.lean` | 855 to 864 |
| `Log.HashSlot`, `Log.hashShaped` | a slot a root write site computes with Keccak-256 from the frame's calldata | `Log/Writes.lean:89` | 873, 878 |

## Definitions the statements unfold to

| Name | Meaning | Definition | Pin |
|---|---|---|---|
| `Gate.code`, `Board.code`, `Executor.code` | the certified bytes | `Gate/Cert.lean:11`, `Board/Cert.lean:1175`, `Executor/Cert.lean:646` |  |
| `Gate.safe` | `0x8d4b5d7e287ddf83c440a19b2dd6037f58723660`, the gate's immutable `safe` | `Gate/Guards.lean:34` | 35 |
| `Gate.watcherIn` | the address in slot 0 of the frame's own storage | `Gate/Guards.lean:37` | 38 |
| `Gate.setPausedSelector`, `vetoSelector`, `setWatcherSelector` | `0x5b95e0a6`, `0xb9180682`, `0x24f48bc5` | `Gate/Guards.lean:40` | 42 |
| `Board.ownerIn` | the address in slot 4 of the frame's own storage | `Board/Guards.lean:25` | 110 |
| `Board.guardianIn` | the low 20 bytes of slot 5 of the frame's own storage | `Board/Guards.lean:28` | 114 |
| `Board.setPausedSelector`, `setGuardianSelector`, `setOwnerSelector`, `postSelector` | `0x16c38b3c`, `0x8a0dac4a`, `0x13af4035`, `0xff6a51ce` | `Board/Guards.lean:31` | 118 |
| `Board.HashSlot` | a slot term of hash shape among the board's root write sites, evaluated on the frame's caller, address and calldata | `Board/Writes.lean:82` | 130 |
| `Board.hashShaped` | `keccak256(key ‖ base)`, possibly plus a constant, with every part known | `Board/Writes.lean:37` | 135 |
| `Executor.decisions` | `0x38143da17afae4c994427744315348c904913b86`, the executor's immutable DecisionLog | `Executor/Guards.lean:26` | 191 |
| `Executor.ownerData` | calldata of `owner()`, `0x8da5cb5b` | `Executor/Guards.lean:29` | 194 |
| `Executor.guardianIn` | the low 20 bytes of slot 3 of the frame's own storage | `Executor/Guards.lean:32` | 197 |
| `Executor.vetoSelector`, `clearVetoSelector`, `setGuardianSelector`, `executeSelector` | `0x1d28dec7`, `0x24736a1d`, `0x8a0dac4a`, `0xfe0d94c1` | `Executor/Guards.lean:35` | 201 |
| `Executor.changeSlot` | `keccak256(id ‖ 7)`, the change's record | `Executor/Execute.lean:32` | 213 |
| `Executor.flagsWord` | the record's third word in the frame's own storage | `Executor/Execute.lean:35` | 216 |
| `Executor.etaOf`, `executedOf`, `vetoedOf` | its low 8 bytes, byte 8, byte 9 | `Executor/Execute.lean:39` | 220 |
| `Executor.markExecuted` | the word with byte 8 set to 1 and every other byte kept | `Executor/Marks.lean:25` | 279 |
| `Board.finalizeSelector` | `0x05261aea`, `finalize(uint256)` | `Board/Finalize.lean:9` | 343 |
| `Board.taskSlot` | `keccak256(id ‖ 11)`, the task's record | `Board/Finalize.lean:12` | 346 |
| `Board.statusOf` | byte 24 of the record's second word | `Board/Finalize.lean:473` | 349 |
| `Board.mask128`, `Board.addrMask` | the low 128 and the low 160 bits | `Board/Settle.lean:73`, `Board/Transfer.lean:392` | 333, 307 |
| `Board.PayOutcome`, `Board.acceptedOf`, `Board.ruledOf` | what a `CALL` of a settling `finalize` frame can be, given the payment flag and the record's second word; byte 25 of the record's second word; byte 18 of an appeal record | `Board/FinalizePay.lean:20`, `Board/FinalizePay.lean:14`, `Board/FinalizeRuled.lean:343` | 420, 416, 469 |
| `Board.AppealOutcome` | what a `CALL` of an appealed task's `finalize` frame can be: the bond transfer to the appellant, or a settlement outcome for the flag and bounty read after it | `Board/FinalizeAppealed.lean:12` | 492 |
| `Board.BondOutcome` | where an appeal bond can go: the appellant, the task's slot 7 address, its poster or its slot 6 address, as stored, for the amount in the appeal record's third word | `Board/RuleWalk.lean:11` | 632 |
| `Board.ruleSelector`, `Board.ruleAppealSelector` | `0x311a6c56`, `0x2347d4d5`; `rule(uint256,uint256)` and `ruleAppeal(uint256,uint256)` | `Board/RulePays.lean:8`, `Board/AppealPays.lean:8` | 667, 687 |
| `Board.feeOf` | the fee of a payout: bits 160 to 175 of the fee-slot word `w` (basis points) times the bounty's low 16 bytes, over 10000 | `Board/PaySettle.lean:240` | 375 |
| `Board.stakingTarget`, `Board.ReleaseCall` | `0x4405…4e3a` masked to an address; a `CALL` whose target word is it | `Board/Settle.lean:451`, `Board/Settle.lean:455` | 336, 339 |
| `Board.tokenWord`, `Board.TransferAt` | `0xc4ec…cdf2`; a `CALL` with no ether to that token whose input is `transfer(to, value)` | `Board/Transfer.lean:389`, `Board/Transfer.lean:400` | 304, 314 |
| `StaticAnswered` | a successful static call with this calldata over this state, and its reply | Blanc, `Blanc/Lift/StaticCall.lean:34` | |
| `mapSlot` | `keccak256(key ‖ base)` | Blanc, `Blanc/Lift/MapSlot.lean:19` | |
| `Sevm.argWord`, `Sevm.selector` | calldata word `4 + 32k`; the first four calldata bytes | Blanc, `Blanc/CommonCore.lean:233`, `:222` | |
| `Exec.Deriv.successfulSstore?` | an `SSTORE` step of a frame, with its key and value | Blanc, `Blanc/ExecutionOccurrence.lean:413` | |
| `CoveredFork` | Prague, Osaka, BPO1 or BPO2 | Blanc, `Blanc/Semantics.lean:167` | |
