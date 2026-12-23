# Claims and where they are stated

Paths are in the patched Blanc tree at commit `63a8b91` (`work/blanc` after `./check.sh`), under `Blanc/Lift/BrainChain/`. The last column is the line in `lean/Claims.lean` where the exact statement is pinned. Names are in `Blanc.Lift.BrainChain`. The premises every theorem carries are listed in the README.

## GuardianGate (`Gate`)

| Claim | Lean name | Statement | Pin |
|---|---|---|---|
| A successful `setPaused(bool,string)` was called by the owners' account, or by the watcher with a nonzero `paused` word | `Gate.setPaused_requires_safe_or_watcher` | `Gate/Guards.lean:450` | 41 |
| A successful `setPaused(false, …)` was called by the owners' account | `Gate.unpause_requires_safe` | `Gate/Guards.lean:468` | 51 |
| A successful `veto(uint256,string)` was called by the owners' account or the watcher | `Gate.veto_requires_safe_or_watcher` | `Gate/Guards.lean:483` | 61 |
| A successful `setWatcher(address)` was called by the owners' account | `Gate.setWatcher_requires_safe` | `Gate/Guards.lean:499` | 70 |
| Every `SSTORE` a gate frame executes writes slot 0, in a `setWatcher` call by the owners' account | `Gate.storage_writes` | `Gate/Writes.lean:33` | 79 |
| The certificate checks against the 1,480 deployed bytes | `Gate.cert_check` | `Gate/Check.lean:87` | 35 |
| Its jump destinations check against the deployed bytes | `Gate.jumps_ok` | `Gate/Jumps.lean:10` | 38 |

## TaskBoard (`Board`)

| Claim | Lean name | Statement | Pin |
|---|---|---|---|
| A successful `setPaused(bool)` was called by the guardian or the owner | `Board.setPaused_requires_guardian_or_owner` | `Board/Guards.lean:360` | 131 |
| A successful `setGuardian(address)` was called by the owner | `Board.setGuardian_requires_owner` | `Board/Guards.lean:376` | 140 |
| A successful `setOwner(address)` was called by the owner | `Board.setOwner_requires_owner` | `Board/Guards.lean:392` | 149 |
| Every `SSTORE` to slot 5 a board frame executes is in `setPaused`, `setGuardian` or `post`, or at a Keccak-addressed slot the call computed as 5 | `Board.pausedWord_writes` | `Board/Writes.lean:90` | 158 |
| The safe-transfer helper's only external instruction is a `CALL`, without ether, to the token word it was given, whose input is `transfer(to, value)` for the recipient and amount it was given, for any free pointer in range (a supporting lemma for the payment theorems) | `Board.safeTransfer_call` | `Board/Transfer.lean:409` | Claims.lean, last block |
| In a settlement with a zero payment flag, every `CALL` any run executes is the release call to the staking contract or `transfer(poster, bounty)` on the payment token, where the poster is the low 20 bytes of the record's first word as stored at the call and the bounty is the low 16 bytes of the record's second word as stored when the settlement started; premise: free pointer below 2^160 at entry (a supporting lemma for the refund theorem) | `Board.settle_refund` | `Board/Settle.lean` | |
| In a `finalize(id)` frame whose task is stored as Open, Hired or Submitted (status 1, 2 or 3), every `CALL` any run of it executes is the release call to the staking contract or `transfer(poster, bounty)` on the payment token, where the poster is the record's first word as stored at the call (low 20 bytes) and the bounty is the low 16 bytes of the record's second word as stored when `finalize` started; premise: the record's second word is not slot 0, the slot the reentrancy guard writes | `Board.finalize_refunds_poster` | `Board/Finalize.lean:342` | Claims.lean, last block |
| For a bond payout entered with a zero first argument, every `CALL` the run executes is `transfer(appellant, bond)` on the payment token, the appellant being the low 20 bytes of the appeal record's second word and the bond the low 16 bytes of its third, both as stored at the call; premises: free pointer in range (a supporting lemma for the payment theorems) | `Board.bond114_call` | `Board/Bond.lean` | Claims.lean, last block |
| In a `finalize(id)` frame whose task is stored as Paid or Refunded (status 6 or 7), no run reaches a `CALL` | `Board.finalize_no_call_status6`, `Board.finalize_no_call_status7` | `Board/FinalizeSettled.lean` | Claims.lean, last block |
| The ruling check the board makes before applying a ruling (three `STATICCALL`s to the DecisionLog) reaches no external instruction other than a `STATICCALL`, whatever the replies | `Board.req148_inside` | `Board/Ruling.lean` | Claims.lean, last block |
| For an appeal bond payout (entry 114) entered with any first argument, every `CALL` any run executes is `transfer(r, bond)` on the payment token for one of four recipients as the board stored them (the appellant, the task's slot 7 address, the task's poster, the task's slot 6 address) and the bond the low 16 bytes of the appeal record's third word; storage is unchanged up to the call | `Board.bond114_gen_call` | `Board/RuleWalk.lean` | Claims.lean, last block |
| The certificate checks against the 17,313 deployed bytes | `Board.cert_check` | `Board/Check.lean:41` | 125 |
| Its jump destinations check against the deployed bytes | `Board.jumps_ok` | `Board/Jumps.lean:10` | 128 |

## DecisionExecutor (`Executor`)

| Claim | Lean name | Statement | Pin |
|---|---|---|---|
| A successful `veto(uint256)` was called by the guardian | `Executor.veto_requires_guardian` | `Executor/Guards.lean:751` | 220 |
| A successful `clearVeto(address,bytes4)` asked the DecisionLog `owner()` and got the caller's address | `Executor.clearVeto_requires_admin` | `Executor/Guards.lean:769` | 229 |
| A successful `setGuardian(address)` asked the DecisionLog `owner()` and got the caller's address | `Executor.setGuardian_requires_admin` | `Executor/Guards.lean:788` | 239 |
| A successful `execute(id)` found the change's `executed` and `vetoed` flags clear and the time inside `[eta, eta + 14 days]` | `Executor.execute_requires_open_change` | `Executor/Execute.lean:270` | 249 |
| Every external instruction an `execute(id)` frame executes is a `CALL`, over storage in which the change's record word is already `markExecuted` of the starting word | `Executor.execute_marks_before_call` | `Executor/Marks.lean:139` | 268 |
| The certificate checks against the 10,011 deployed bytes | `Executor.cert_check` | `Executor/Check.lean:33` | 214 |
| Its jump destinations check against the deployed bytes | `Executor.jumps_ok` | `Executor/Jumps.lean:10` | 217 |

## Definitions the statements unfold to

| Name | Meaning | Definition | Pin |
|---|---|---|---|
| `Gate.code`, `Board.code`, `Executor.code` | the certified bytes | `Gate/Cert.lean:11`, `Board/Cert.lean:1109`, `Executor/Cert.lean:646` | |
| `Gate.safe` | `0xdfefbdbf680568e8dc44abbbd657c0701964cc8c`, the gate's immutable `safe` | `Gate/Guards.lean:34` | 19 |
| `Gate.watcherIn` | the address in slot 0 of the frame's own storage | `Gate/Guards.lean:37` | 22 |
| `Gate.setPausedSelector`, `vetoSelector`, `setWatcherSelector` | `0x5b95e0a6`, `0xb9180682`, `0x24f48bc5` | `Gate/Guards.lean:40`, `:43`, `:46` | 26, 29, 32 |
| `Board.ownerIn` | the address in slot 4 of the frame's own storage | `Board/Guards.lean:25` | 94 |
| `Board.guardianIn` | the low 20 bytes of slot 5 of the frame's own storage | `Board/Guards.lean:28` | 98 |
| `Board.setPausedSelector`, `setGuardianSelector`, `setOwnerSelector`, `postSelector` | `0x16c38b3c`, `0x8a0dac4a`, `0x13af4035`, `0xff6a51ce` | `Board/Guards.lean:31`, `:34`, `:37`, `Board/Writes.lean:26` | 102, 105, 108, 111 |
| `Board.HashSlot` | a slot term of hash shape among the board's root write sites, evaluated on the frame's caller, address and calldata | `Board/Writes.lean:82` | 114 |
| `Board.hashShaped` | `keccak256(key ‖ base)`, possibly plus a constant, with every part known | `Board/Writes.lean:37` | 119 |
| `Executor.decisions` | `0x53e0137e45c8bac1018802ad36060cdda3b159f0`, the executor's immutable DecisionLog | `Executor/Guards.lean:27` | 176 |
| `Executor.ownerData` | calldata of `owner()`, `0x8da5cb5b` | `Executor/Guards.lean:30` | 179 |
| `Executor.guardianIn` | the low 20 bytes of slot 3 of the frame's own storage | `Executor/Guards.lean:33` | 182 |
| `Executor.vetoSelector`, `clearVetoSelector`, `setGuardianSelector`, `executeSelector` | `0x1d28dec7`, `0x24736a1d`, `0x8a0dac4a`, `0xfe0d94c1` | `Executor/Guards.lean:36`, `:39`, `:42`, `Executor/Execute.lean:29` | 186, 189, 192, 195 |
| `Executor.changeSlot` | `keccak256(id ‖ 7)`, the change's record | `Executor/Execute.lean:32` | 198 |
| `Executor.flagsWord` | the record's third word in the frame's own storage | `Executor/Execute.lean:35` | 201 |
| `Executor.etaOf`, `executedOf`, `vetoedOf` | its low 8 bytes, byte 8, byte 9 | `Executor/Execute.lean:39`, `:42`, `:45` | 205, 208, 211 |
| `Executor.markExecuted` | the word with byte 8 set to 1 and every other byte kept | `Executor/Marks.lean:25` | 264 |
| `Board.finalizeSelector` | `0x05261aea`, `finalize(uint256)` | `Board/Finalize.lean:9` | |
| `Board.taskSlot` | `keccak256(id ‖ 10)`, the task's record | `Board/Finalize.lean:12` | |
| `Board.statusOf` | byte 24 of the record's second word | `Board/Finalize.lean:338` | |
| `Board.mask128`, `Board.addrMask` | the low 128 and the low 160 bits | `Board/Settle.lean`, `Board/Transfer.lean` | |
| `Board.BondOutcome` | where an appeal bond can go: the appellant, the task's slot 7 address, its poster or its slot 6 address, as stored, for the amount in the appeal record's third word | `Board/RuleWalk.lean` | |
| `Board.stakingTarget`, `Board.ReleaseCall` | `0x1fd8…0ff0` masked to an address; a `CALL` whose target word is it | `Board/Settle.lean` | |
| `Board.tokenWord`, `Board.TransferAt` | `0x8ebf…c451`; a `CALL` with no ether to that token whose input is `transfer(to, value)` | `Board/Transfer.lean` | |
| `StaticAnswered` | a successful static call with this calldata over this state, and its reply | Blanc, `Blanc/Lift/StaticCall.lean:34` | |
| `mapSlot` | `keccak256(key ‖ base)` | Blanc, `Blanc/Lift/MapSlot.lean:19` | |
| `Sevm.argWord`, `Sevm.selector` | calldata word `4 + 32k`; the first four calldata bytes | Blanc, `Blanc/CommonCore.lean:233`, `:222` | |
| `Exec.Deriv.successfulSstore?` | an `SSTORE` step of a frame, with its key and value | Blanc, `Blanc/ExecutionOccurrence.lean:413` | |
| `CoveredFork` | Prague, Osaka, BPO1 or BPO2 | Blanc, `Blanc/Semantics.lean:167` | |
