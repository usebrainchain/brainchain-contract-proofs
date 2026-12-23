# A recorded run

`./check.sh`, the controls and BrainChain's checker, run on 1 December 2026 on an x86-64 Linux machine (Ubuntu 24.04.5, 8 vCPUs, 30 GB of memory) against BrainChain mainnet, at blocks 6296 to 6301. Home paths are shortened to `~`.

## check.sh

Twenty-fourth patch (the payment theorems restated over the frame's own replies; `RunReplies.lean`, `RunRepliesRefute.lean`, `Board/Premises.lean`; the twenty-fifth does the same for set 3.7.0): `SET=3.6.0 ./check.sh` PASS in 4 min 23 s on 23 December, 47 theorems (the 42 about the contracts and five in `Board/Premises.lean`), 66 modules replayed, 103 pinned statements, axioms standard, head `5ddc0882`, the bytes identical to `eth_getCode` on chain 274663.

Until this patch, nine payment theorems (`finalize_pays_graded`, `finalize_pays_disputed`, `finalize_pays_ruled`, `finalize_pays_appealed`, `finalize_pays_on_acceptance`, `rule_pays_on_ruling`, `ruleAppeal_pays_on_ruling`, `rule_pays_on_ruling_by_log`, `ruleAppeal_pays_on_ruling_by_log`) took as premises that every `CALL` and every `STATICCALL` the model allows, from any machine state, returns fewer than 2^200 bytes. The entries below describe that premise as a bound on the frame's replies; as stated it was stronger. `Board.runFree_replies_refuted` proves it false for every frame below the call-depth limit, that is, every frame that can still make a call, so for such frames those nine statements held without saying anything. Each now takes `CallReplies R N`, the same bound for the `CALL` and `STATICCALL` nodes of the frame's own run before the call in question; `Board.replies_witness` shows it holds up to the frame's first node.

The same patch ties the words the conclusions read to the run. Where a statement read a flag or the bounty from "some world" (`∃ d : Devm`), it now reads it from a node of the frame's own run (`RunNode`); `Board.free_word` shows the old form fixed nothing about the word. The by-record theorems' three DecisionLog reads were stated as `∃ b, StaticAnswered …` for an unconstrained world `b`; each is now a `STATICCALL` node of the run answered from that node's world (`StaticReply`), and `req148F_returned` states them as lifted steps answered from the world each step starts in (`StaticStep`). `Board.taskSlot_witness` and `Executor.changeSlot_witness` show the Keccak-256 slot premises hold for task 1 and change 1. The proofs of the earlier theorems did not change beyond carrying the new premise and naming the nodes.

Eighteenth and nineteenth patches (the ruling check's three reads of the DecisionLog carried through its decode; `req148F_returned`, `rule_pays_on_ruling_by_log`, `ruleAppeal_pays_on_ruling_by_log`): `./check.sh` PASS in 4 min 53 s on 3 December, 42 theorems, 62 modules replayed, 93 pinned statements, axioms standard, head `0cfa8e9a`. The old ruling theorems stay as they were. The new ones add a memory image that records facts about byte windows (`MFact`, `PtrInvF`): a decoder that copies a reply into a struct keeps the words the log sent, so the payment flag is stated from the record's confidence and answer words, and each of the three `STATICCALL`s is stated with its calldata and success. Not claimed: the record's subject word, the history of the stored words, the bond's recipient in `ruleAppeal`, and that the three reads are made from the one world state (each is some state of the frame).

Fifteenth to seventeenth patches (the ruling check `req148_inside` and `req148_returned`; `rule_pays_on_ruling` with the bond payout for any first argument, `bond114_gen_call` and `bond114_gen_returned`; `ruleAppeal_pays_on_ruling`): `./check.sh` PASS in 5 min 21 s on 3 December, 39 theorems, 54 modules replayed, 82 pinned statements, axioms standard, head `7394caf5`. The ruling check (entry 148) makes three `STATICCALL`s to the DecisionLog (who may rule, the decision's record, a confirmation read) and decodes each reply into memory; `req148_inside` shows by a closed-set check (`ExecsOkSet`, `decide +kernel`) that no run of it reaches an external instruction other than a `STATICCALL`, and `req148_returned` that a returning run leaves an image of memory with a free pointer at most 2^203 above the start, under the premise that every `STATICCALL` reply is shorter than 2^200 bytes. What the DecisionLog returned is not tracked, so the two ruling theorems say which `CALL`s can happen for which flags, not that the flag equals the DecisionLog's verdict. The flag of a `rule` settlement is the accepted flag the board read, or 0 or 1; that of a `ruleAppeal` settlement is the appeal record's ruled flag, or 0 or 1.

Fourteenth patch (`finalize_no_call_status6`, `finalize_no_call_status7`, then the combining theorem `finalize_pays_on_acceptance`): `./check.sh` PASS in 4 min 43 s on 3 December, 33 theorems, 49 modules replayed, 73 pinned statements. The combining theorem takes a `finalize` frame whose task is stored in any status from 1 to 9 and says, by that status, what every `CALL` can be: statuses 1 to 3 the release or the refund to the poster; 4 and 5 the release, the refund (stored accepted flag zero) or the fee and payee transfers (nonzero); 8 the same on the stored ruling flag; 9 the appeal bond's transfer to the appellant or a settlement call; 6 and 7 (Paid, Refunded) no call at all, since `finalize` reverts there. It is the five earlier walks glued by case analysis on the status, with the premises of all of them (the record's slots are not slot 0, and no reply to a `CALL` or `STATICCALL` of the frame is 2^200 bytes or longer). Not claimed: that the poster, appellant, flag and bounty fields keep their values between calls; that the appealed settlement's flag and bounty equal what `finalize` started with. lean-check v0.2.0 kit `kits/board-acceptance` (id `2a95f4f7…1003`) admitted in 663 s; `finalize_pays_on_acceptance` accepted (15.3 s, standard axioms only); the verdict is in `kits/board-acceptance/verdicts.json`, local and unsigned.

Thirteenth patch (`finalize_pays_appealed`, with `bond114_call` and `bond114_returned` for the appeal bond's payout): `./check.sh` PASS in 5 min 1 s on 2 December, 30 theorems, 47 modules replayed, 70 pinned statements. For a `finalize` frame whose task is stored as Appealed (status 9), every `CALL` is the bond transfer to the appellant (the address in the appeal record's second word, the amount the low 16 bytes of its third), or a call of the settlement: the release, the refund or the fee and payee transfers. The ruling flag and the bounty of that settlement are read from storage after the bond transfer, so the statement gives them as the board's storage held them then and does not tie them to their values when `finalize` started. Premise: no reply to a `CALL` or `STATICCALL` of the frame is 2^200 bytes or longer. The patch also generalises the free-pointer bound of the settlement lemmas from 2^160 to 2^250 (`settle_refund_gen`, `settle_pay_gen`; `settle_refund` and `settle_pay` keep their statements as corollaries), because the bond transfer leaves the pointer up to 2^201 above where it started, and `body112` takes any pointer in range.

Eleventh and twelfth patches (`finalize_pays_graded`, `finalize_pays_disputed`, then `finalize_pays_ruled` with the release call that follows its settlement): `./check.sh` PASS in 4 min 29 s on 2 December, 28 theorems, 45 modules replayed, 67 pinned statements. Each says, for a `finalize` frame whose task is stored in that status, that every `CALL` is the release call to the staking contract, the refund to the poster (stored payment flag zero) or the fee and payee transfers (flag nonzero); the flag is byte 25 of the record's second word for graded and disputed tasks and byte 18 of the appeal record for ruled ones. Premises: no reply to a `CALL` or `STATICCALL` of the frame is 2^200 bytes or longer, and for ruled tasks the appeal record's slot is not slot 0. Appealed tasks (status 9) are not walked yet.

Ninth and tenth patches (the helper's return lemma `safeTransfer_returned`; the payment arm of a settlement, `settle_pay`, with the fee and payee transfers): `./check.sh` PASS in 4 min 43 s on 2 December, 25 theorems, 43 modules replayed, 61 pinned statements. `safeTransfer_returned` and `settle_pay` are supporting lemmas, not yet a statement about `finalize`. They assume that no reply to a `CALL` or `STATICCALL` of the frame is 2^200 bytes or longer, which the EVM's gas rule enforces and the model does not; `settle_pay` also assumes a nonzero payment flag and a free pointer below 2^160 at entry. The fee-slot word and the bounty reach the statement as the record stood when the payment arm began, so the fee is a function of that word and not a claim about the fee slot's history.

Eighth patch (the settlement walk and `finalize_refunds_poster`): `./check.sh` PASS in 4 min 23 s, 23 theorems, 41 modules replayed. The theorem's premises are the usual frame ones, the stored status (1, 2 or 3) and that the record's second word is not slot 0; it says nothing about statuses 4 to 9, and the poster is read as stored at the call.

Seventh patch (the safe-transfer helper lemma, first step of the payment rule): `./check.sh` PASS in 4 min 24 s, 21 theorems, 39 modules replayed.

`./check.sh` passed at commit `3593283` of this repository in 4 min 41 s, in a fresh `WORK` directory: Blanc fetched from its author's repository, the six patches applied, every Blanc and BrainChain module the theorems need built. The Lean toolchain and the Mathlib cache were already on the machine, so their downloads (about 1.5 minutes on a first run) are not in the figure. The patches rebuilt Blanc commit `63a8b91ff4956cdd9b47d31520e351b7c9f67eb2` hash for hash (tree `1a20d75b`). The largest single process reached 6.0 GB. Earlier runs with the first three and the first five patches passed in 5 min 49 s and 5 min 34 s and rebuilt `89ba95d` and `a8923b6`.

All 23 theorems in `lean/Axioms.lean` depend on `[propext, Classical.choice, Quot.sound]` and nothing else.

```

== host
cores 8, memory 30 GB, free disk 27 GB under ~/cp/work

== sources: Blanc bdb298483ac6cf82e70732df378aa8b443f7ec1c plus lean/patches
63a8b91 brainchain: execute marks the change executed before its call
a8923b6 brainchain: who can veto or clear a veto at the executor, and when a change can run
a8774f9 lift: register the decision executor runtime of brainchain 3.6.0
89ba95d brainchain: who can pause the task board, through the gate and on the board
cb29454 lift: register the guardian gate and task board runtimes of brainchain 3.6.0
92088ee lift: skip jumpdest bytes in the cbor trailer when scanning opcodes
HEAD 63a8b91ff4956cdd9b47d31520e351b7c9f67eb2; toolchain leanprover/lean4:v4.35.0, dependency pins unchanged from Blanc
-- 4s

== lean toolchain
elan 4.4.0 (3cc76985a 2026-11-18)
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
-- 0s

== mathlib cache
Decompressed 9030 already-cached file(s)
Completed successfully in 24451 ms!
-- 68s

== build the BrainChain modules (log: ~/cp/work/logs/build.log)
Build completed successfully (1267 jobs).
-- 15s

== trust surface: no sorry, admit, native_decide, implemented_by, extern, axiom, opaque or unsafe
38 Lean modules added by the patches, plus lean/Claims.lean: clean
-- 0s

== the certified bytes are the deployed contracts
gate: certified bytes 1480, sha256 3afb4a48cdac97d7ab4d728c09f1c20c107279c7e73c523db29b98dec9d7aac1
gate: eth_getCode(0x3e5e23a5fF6548958ab3dDf42c51A59713cE550C) on chain 274663 is identical
board: certified bytes 17313, sha256 f6b5c6254c9462c1f08fba8cc04eabcdb742d84eea66709d56d14fefc321b7ea
board: eth_getCode(0xf72857aABB25Fe1393b57d2356A090A7000ED13e) on chain 274663 is identical
executor: certified bytes 10011, sha256 1eaf452b420dabde6aef8e313153336b61e1ba9126ece3e8473547c0885ba06f
executor: eth_getCode(0x0eDd6c7dC362BC8ee4601A09d72eB7c651FcD88f) on chain 274663 is identical
-- 4s

== exact statements (lean/Claims.lean)
46 pinned statements match the theorems
-- 5s

== axioms (lean/Axioms.lean)
20 theorems, none beyond propext, Classical.choice and Quot.sound
-- 2s

== kernel replay with leanchecker (38 modules, 4 at a time)
ok   Blanc.Lift.BrainChain.Board.Cert
ok   Blanc.Lift.BrainChain.Board.Check
ok   Blanc.Lift.BrainChain.Board.CheckPart0
ok   Blanc.Lift.BrainChain.Board.CheckPart1
ok   Blanc.Lift.BrainChain.Board.CheckPart2
ok   Blanc.Lift.BrainChain.Board.CheckPart3
ok   Blanc.Lift.BrainChain.Board.CheckTries
ok   Blanc.Lift.BrainChain.Board.Guards
ok   Blanc.Lift.BrainChain.Board.Jumps
ok   Blanc.Lift.BrainChain.Board.Writes
ok   Blanc.Lift.BrainChain.BoardWs.Ann
ok   Blanc.Lift.BrainChain.BoardWs.Check
ok   Blanc.Lift.BrainChain.BoardWs.Check0
ok   Blanc.Lift.BrainChain.BoardWs.Check1
ok   Blanc.Lift.BrainChain.BoardWs.Check2
ok   Blanc.Lift.BrainChain.BoardWs.Check3
ok   Blanc.Lift.BrainChain.Executor.Cert
ok   Blanc.Lift.BrainChain.Executor.Check
ok   Blanc.Lift.BrainChain.Executor.CheckPart0
ok   Blanc.Lift.BrainChain.Executor.CheckPart1
ok   Blanc.Lift.BrainChain.Executor.CheckPart2
ok   Blanc.Lift.BrainChain.Executor.CheckPart3
ok   Blanc.Lift.BrainChain.Executor.CheckTries
ok   Blanc.Lift.BrainChain.Executor.Execute
ok   Blanc.Lift.BrainChain.Executor.Guards
ok   Blanc.Lift.BrainChain.Executor.Jumps
ok   Blanc.Lift.BrainChain.Executor.Marks
ok   Blanc.Lift.BrainChain.Gate.Cert
ok   Blanc.Lift.BrainChain.Gate.Check
ok   Blanc.Lift.BrainChain.Gate.Guards
ok   Blanc.Lift.BrainChain.Gate.Jumps
ok   Blanc.Lift.BrainChain.Gate.Writes
ok   Blanc.Lift.BrainChain.GateWs.Ann
ok   Blanc.Lift.BrainChain.GateWs.Check
ok   Blanc.Lift.BrainChain.GateWs.Check0
ok   Blanc.Lift.BrainChain.Query
ok   Blanc.Lift.BrainChain.ReachKit
ok   Blanc.Lift.BrainChain.Walk
-- 183s

PASS: 20 theorems about BrainChain contracts on chain 274663, on bytes identical to the chain, in 4 min 41 s
```

## Controls

Run from `work/blanc` after the check.

`python3 -I controls/statement-mutants.py`: 20 of 20 rejected.

```
S01 safe address moved by one: rejected (Tactic `decide` proved that the proposition)
S02 watcher read from slot 1: rejected (Tactic `rewrite` failed: Did not find an occurrence of the pattern)
S03 setPaused selector swapped for veto's: rejected (Tactic `decide` proved that the proposition)
S04 watcher may unpause: rejected (Type mismatch)
S05 veto by the Safe only: rejected (Type mismatch)
S06 watcher set by the watcher: rejected (Type mismatch)
S07 gate writes slot 1: rejected (Application type mismatch: The argument)
S08 board owner read from slot 3: rejected (Application type mismatch: The argument)
S09 board guardian read from slot 6: rejected (Application type mismatch: The argument)
S10 guardian replaced by the guardian: rejected (Type mismatch)
S11 board pause by the guardian only: rejected (Type mismatch)
S12 paused word written by setGuardian is left out: rejected (Application type mismatch: The argument)
S13 executor's DecisionLog moved by one: rejected (Tactic `decide` proved that the proposition)
S14 owner() selector changed: rejected (Tactic `decide` proved that the proposition)
S15 executor guardian read from slot 4: rejected (Application type mismatch: The argument)
S16 changes read from mapping slot 8: rejected ((deterministic) timeout at `whnf`, maximum number of heartbeats (20000)
S17 executed read from byte 10: rejected (maximum recursion depth has been reached)
S18 grace period one second shorter: rejected (Type mismatch)
S19 executed marked in byte 9: rejected (unsolved goals)
S20 the external instruction is a STATICCALL: rejected (Tactic `rfl` failed: The left-hand side)
20 of 20 statement mutants rejected
```

`bash controls/execute-mark-mutant.sh`: the executor mutant (sha256 `88d3a430054caa597435e98a1d695147833d7632276bb8af15cf984ea538a436`, byte `0x18c1` changed from `0x01` to `0x00`, so the record is written with `executed` left at 0) yields a certificate that checks against its bytes, and `execute_requires_open_change` still holds on it; the proof of `execute_marks_before_call` fails on it at the step that reads the written word (`Marks.lean:128`).

`bash controls/gate-unpause-mutant.sh`: the mutant (sha256 `8fa7a448ea9cdeb597da6fa9571d5a401748e4e4316c4bb16883eaf1ed4a64cf`) yields a certificate that checks against its bytes; the proof of `setPaused_body`, on which `setPaused_requires_safe_or_watcher` rests, fails on it (lines 284 to 314 of the copied `Gate/Guards.lean`: the branch fact it needs is no longer the one the bytes give).

`bash controls/transfer-selector-mutant.sh`: the board mutant (sha256 `12e4629adae2aa2842191e4becc85903313b2ceda30c4de2b46c22052bff1c21`, byte `0x3713` changed from `0xa9` to `0xa8`, so the helper encodes another selector) yields a certificate that checks against its bytes; the proof of `safeTransfer_call` fails on it at the step that reads the window's bytes back (`Transfer.lean:535`). `python3 controls/statement-mutants.py`: 26 of 26 statement mutants rejected (six new, on the helper's statement).

`bash controls/refund-recipient-mutant.sh`: the board mutant (sha256 `2cb15d8f38818b3ad6a77bf81a6be7f119176eaff6c887ec476d80501ff4612a`, byte `0x2e11` changed from `0x83` to `0x82`, so a refund reads its recipient from another stack item) yields a certificate that checks against its bytes, and `safeTransfer_call` still holds on it; the settlement proof fails on it at `Settle.lean:446`, where the refund call's arguments are matched with the helper. `python3 controls/statement-mutants.py`: 34 of 34 statement mutants rejected (eight on `finalize_refunds_poster`; two of them, the amount word and the record slot, are rejected by the elaborator running out of its step budget rather than by a type error).

`bash controls/payee-slot-mutant.sh`: the board mutant (sha256 `afe87d47f48ab9f1f272f0620775e7c033a05b3d19e341b5011dce6d1047e5f7`, byte `0x2d5b` changed from `0x06` to `0x07`, so a payout reads its payee from the fee recipient's slot) yields a certificate that checks against its bytes, and `safeTransfer_call` and `safeTransfer_returned` still hold on it; the proof of the payee transfer fails on it at `PaySettle.lean:234`, where the call's recipient is matched with the payee slot. `python3 controls/statement-mutants.py`: 42 of 42 statement mutants rejected (eight new: two on `safeTransfer_returned`, six on `settle_pay` and `feeOf`; the fee-divisor mutant is rejected by the elaborator's recursion limit and the "payee receives the bounty and the fee" mutant by its step budget, not by a type error). Both runs on compute-1 in sessions of a few minutes each, the machine being a spot instance; the statement mutants were run in slices.

`bash controls/accepted-flag-mutant.sh`: the board mutant (sha256 `7c902c585173531f354305dee15f9ae3da8f52bd04d8f0d7aecdd009ea377ff4`, byte `0x916` changed from `0x19` to `0x18`, so a graded task's accepted flag is read from byte 24) yields a certificate that checks against its bytes, the settlement lemmas and the refund walk still hold on it, and the graded and disputed walks fail on it (`FinalizePay.lean:332` and `:645`). `bash controls/ruled-flag-mutant.sh`: the board mutant (sha256 `79b58c904a23ef5f3ab6cb4fbd92f3d8e48f9b3eedfd001251c7ea86db8ba043`, byte `0xae2` changed from `0x90` to `0x88`, so a ruled task's flag is read from another byte) yields a certificate that checks, the graded and disputed walks still hold on it, and the ruled walk fails (`FinalizeRuled.lean:680`). `python3 controls/statement-mutants.py`: 50 of 50 statement mutants rejected (eight new; the ruling-slot mutant is rejected by the elaborator's step budget, not by a type error).

`bash controls/bond-recipient-mutant.sh`: the board mutant (sha256 `a33309d7aef67c4be79bc3dca8029093e46e8484f0a9d8b9d9c9c56a9f8727ff`, byte `0x2f87` changed from `0x01` to `0x03`, so the appeal bond is paid to the address in another word of the appeal record) yields a certificate that checks, every settlement walk up to the ruled one still holds on it, and the bond payout proof fails (`Bond.lean:158`). `python3 controls/statement-mutants.py`: ten new statement mutants (S51 to S60: the bond's recipient and amount slots, the amount's mask, each disjunct of `AppealOutcome` removed, the ruling slot, the walk run on a ruled task, the status premise dropped, and the two on `bond114_call`) all rejected; S53 and S56 fall to the elaborator's step budget, not to a type error.

`bash controls/appealed-status-mutant.sh`: the board mutant (sha256 `f27823602fc197e67353d25f3a29d1045f5a2d12fa97c38833cf29f353a83334`, byte `0xb10` changed from `0x03` to `0x01`, so the last status check of `finalize` refuses an appealed task) yields a certificate that checks, the settlement lemmas and the walks of statuses 1 to 5 and 8 still hold on it, and the appealed walk fails (`FinalizeAppealed.lean:283`, the elaborator's step budget), which takes the combining theorem with it. `python3 controls/statement-mutants.py`: 68 of 68 statement mutants rejected (eight new, S61 to S68: the ruling slot and the accepted flag swapped in the combined statement, the refund's address slot, the appealed clause dropped, status clauses moved, and the settled-task walk on another status or without its status premise); the harness now accepts a pattern that occurs in a lemma and in its wrapper and mutates both. S61 to S63 fall to the elaborator's recursion or step budget, not to a type error.

`bash controls/ruling-check-mutant.sh`: the board mutant (sha256 `ac49534adb2e19748ea498dbf5b2c465239901885f60a8268c9291adec46986d`, byte `0x3082` changed from `0xc0` to `0xc1`, so the ruling check allocates 0xc1 bytes for the decision record) yields a checked certificate, the settlement lemmas and the bond payout still go through on it, and the proof of the ruling check fails at `Ruling.lean:536`.

`bash controls/rule-flag-mutant.sh`: the board mutant (sha256 `d509314e2adf5cfebe04b1b898a0d77b3fc9cc9f9fb4d2cd8881768167e77222`, byte `0x138b` changed from `0x84` to `0x83`, so `rule` settles with another stack word than the ruling's flag) yields a checked certificate, the ruling check still holds on it, and the proof of the ruling's settlement fails at `RuleWalk.lean:283`.

`bash controls/ruleappeal-flag-mutant.sh`: the board mutant (sha256 `0a986eb1705f58a891fc56565debe362754c7c766a7cc77f4f041193dd681c5f`, byte `0xf5b` changed from `0x83` to `0x82`, so `ruleAppeal` settles another task than the one it ruled on) yields a checked certificate, the ruling's settlement still holds on it, and the proof of the appealed ruling's settlement fails at `AppealWalk.lean:137` and `:142`.

Statement mutants S69 to S83 (`python3 -I controls/statement-mutants.py 69 83`): 15 of 15 rejected. S76 and S80 (a moved selector) fall because the walk no longer finds the entry it expects; S79, S82 and S83 fall to the heartbeat limit, not to a type error, as S37 and S40 did.

Statement mutants S84 to S100 (`python3 -I controls/statement-mutants.py 84 100`): 17 of 17 rejected. S84, S88, S89 and S94 fall to a heartbeat limit, S92 to the recursion limit, S93 to `decide`, the rest to a type error.

S1 to S108 against the twentieth-patch tree of `main`, whose modules are byte for byte those of the twenty-fourth patch here (`python3 -I controls/statement-mutants.py 1 108`, in four slices of 27 on 23 December): 108 of 108 rejected. The DecisionLog mutants move to S109 to S123; the DecisionLog's modules did not change. S101 to S105 cut the reply premise of a payment theorem back to the frame's first node (`CallReplies R R`), S106 and S107 move a DecisionLog reply of a by-record theorem off the frame's run, and S108 drops the depth premise of `runFree_replies_refuted`; each was rejected with a type error or, for S108, an unknown identifier where the proof uses the dropped premise. Twenty mutants fall to the elaborator's budget rather than to a type error: S16, S27, S32, S40, S49, S53, S56, S61, S62, S63, S79, S82, S83, S84, S88, S89 and S94 to the heartbeat limit, and S17, S37 and S92 to the recursion limit.

Bytecode mutants for the by-record proofs, both from `work/blanc`: `controls/log-answer-constant-mutant.sh` (board byte 0x1307, the constant `rule` compares the answer word with, 0x01 to 0x02) and `controls/log-appeal-answer-mutant.sh` (byte 0xebe, the same constant in `ruleAppeal`). Each mutant still yields a checked certificate, and the earlier ruling proofs, the ruling check and its memory walk still hold on it; the by-record proof fails (`RulePaysLog.lean:278`, `AppealLog.lean:360`).

`forge test` in `tests/` (Foundry 1.8.1, solc 0.8.24): 4 of 4 pass. The deployed gate bytes refuse an unpause by a stranger and by the watcher and accept it from the owners' account; the mutant accepts it from a stranger.

## The source and the seats

`scripts/rebuild.sh`: usebrainchain/brainchain at `v3.6.0`, built with solc 0.8.24, gives 1,480, 17,313 and 10,011 bytes, identical to `onchain/` once the immutables are filled in, metadata aside.

`scripts/seats.sh` at block 6301: the gate's watcher is `0xc29d469ad0b802b8cf65e1c38fccf1428bcbab13`, the board's guardian is the gate, its paused flag is 0, its owner is the decision executor, the executor's guardian is the gate and its time lock 172,800 s, the DecisionLog's `owner()` is the admin timelock `0xb23f49390061b1e7faf0f99b146e491ee1574b1e`, and the Safe proposes there with a minimum delay of 172,800 s.

## lean-check

lean-check v0.2.0 (`664b45a`), its kit image built from `kit/Dockerfile`, `RPC_URL=https://rpc.usebrainchain.com`. The gate and board kits were admitted against the three-patch model: the chain returned the pinned bytes at block 6296, the model rebuilt head `89ba95d` and tree `f0ab2b69`, its 25 changed modules and `Challenge.lean` replayed through the kernel, and the reference solution passed. Admitting the gate kit took 9 minutes (Mathlib cache 88 s, build 279 s, kernel replay 157 s); the board kit reused the built model and took 3 minutes.

The executor kit now pins the six-patch model (head `63a8b91`, tree `1a20d75b`; kit `5d78768a…fe0`). Its first admission, against the five-patch model (kit `0b7be8f7…4f31`), left the rebuilt Mathlib files readable by their owner only, so the checker's container could not read them until the kit directory was made readable by every user; the four theorems of that kit were then accepted. The six-patch admission reused the built model and took 4 min 21 s (kernel replay 196 s), with the reference check passing inside admission; one earlier attempt was cut short when the machine stopped.

Every theorem was checked as a delivery in a fresh container without network. All were accepted, each in 16 to 19 seconds, with the axioms `propext`, `Classical.choice` and `Quot.sound`:

| Kit | Kit id | Theorem | Verdict |
|---|---|---|---|
| gate | `62422e0b…7087` | `setPaused_requires_safe_or_watcher` | accepted |
| gate | | `unpause_requires_safe` | accepted |
| gate | | `veto_requires_safe_or_watcher` | accepted |
| gate | | `setWatcher_requires_safe` | accepted |
| gate | | `storage_writes` | accepted |
| board | `f1df40d4…3581` | `setPaused_requires_guardian_or_owner` | accepted |
| board | | `setGuardian_requires_owner` | accepted |
| board | | `setOwner_requires_owner` | accepted |
| board | | `pausedWord_writes` | accepted |
| executor | `5d78768a…8fe0` | `veto_requires_guardian` | accepted |
| executor | | `clearVeto_requires_admin` | accepted |
| executor | | `setGuardian_requires_admin` | accepted |
| executor | | `execute_requires_open_change` | accepted |
| executor | | `execute_marks_before_call` | accepted |

Board payments kit (`kits/board-payments`, kit `999dce04…83f6`, the eight-patch model, head `15728d9`, tree `5b43ca96`): admission 607.7 s on compute-1 (Mathlib cache 86.7 s, build 306.4 s, kernel replay 201.5 s); `finalize_refunds_poster` accepted in 16.3 s with `propext`, `Classical.choice`, `Quot.sound`. The reference check inside admission is that verdict; there are no further deliveries yet.

Board ruling kit (`kits/board-ruling`, kit `23c7d6ea…f47d`, the seventeen-patch model, head `7394caf5`, tree `d90568e1`): admission 723 s on compute-1 (Mathlib cache 90.7 s, build 397.0 s, challenge 2.4 s, kernel replay 225.6 s); `rule_pays_on_ruling` accepted in 16.5 s and `ruleAppeal_pays_on_ruling` in 16.4 s, both with the axioms `propext`, `Classical.choice` and `Quot.sound` (`kits/board-ruling/verdicts.json`). A first admission of this kit left the challenge importing only `AppealPays`, which does not import `RulePays`, so the reference was rejected at `compile proof` with an unknown identifier; the challenge now imports both. A delivery that offers the `ruleAppeal` proof for the `rule` statement was rejected by the delivery lint (it must state exactly `type_of% @BrainChainKit.BoardRuling.rule_pays_on_ruling`). The kit's patch URLs point at commit `681e4ab`.

Board ruling-by-record kit (`kits/board-ruling-log`, kit `6a032462…963a`, the nineteen-patch model, head `0cfa8e9a`, tree `93aead88`; its patches are read from this repository at commit `0e6e27d`): admission 826 s on compute-1 (Mathlib cache 91.9 s, build 472.1 s, challenge 2.6 s, kernel replay 244.5 s); `rule_pays_on_ruling_by_log` accepted in 17.0 s and `ruleAppeal_pays_on_ruling_by_log` accepted in 17.0 s, both with `propext`, `Classical.choice` and `Quot.sound`. Verdicts in `kits/board-ruling-log/verdicts.json`. As before, the admission is a local run and the verdicts are not signed.

Kits for the restated payment theorems, 23 December (the same files as on `main`, which pin its twenty-patch model; its modules are those of the twenty-fourth patch here): lean-check v0.3.1 (`4f58506`), its kit image built from `kit/Dockerfile`, on an 8-vCPU machine with 30 GB of memory, `RPC_URL=https://rpc.usebrainchain.com`. The board acceptance, ruling and ruling-by-record kits now state the restated theorems and pin the twenty-patch model (head `f9545712`, tree `62de55e7`; patches read from this repository at commit `92c07de`), building only the modules their `Challenge.lean` imports. Each admission read the board's bytes at block 6296, equal to the certified code, rebuilt the model, replayed the changed modules it built and `Challenge.lean` through the kernel, and passed the reference solution. Every theorem was then checked as a delivery in a fresh container without network:

| Kit | Kit id | Admission | Theorem | Verdict |
|---|---|---|---|---|
| board-acceptance | `fe8ea7a3…7220` | 504 s, 24 modules replayed | `finalize_pays_on_acceptance` | accepted, 20.9 s |
| board-ruling | `c546d04e…f8ec` | 538 s, 26 modules replayed | `rule_pays_on_ruling` | accepted, 20.6 s |
| board-ruling | | | `ruleAppeal_pays_on_ruling` | accepted, 20.6 s |
| board-ruling-log | `aadbe196…8d41` | 629 s, 34 modules replayed | `rule_pays_on_ruling_by_log` | accepted, 20.7 s |
| board-ruling-log | | | `ruleAppeal_pays_on_ruling_by_log` | accepted, 21.3 s |

Each with `propext`, `Classical.choice` and `Quot.sound` only. These kit ids replace the earlier ones of those three kits; the verdicts are in each kit's `verdicts.json`, from local runs and not signed.

A control delivery to the new ruling-by-record kit that offers `rule_pays_on_ruling` as a proof of `rule_pays_on_ruling_by_log` was rejected (exit 1): the proof file does not compile, with a type mismatch.

A control delivery that offers `setWatcher_requires_safe` as a proof of `veto_requires_safe_or_watcher` was rejected at the `compile proof` stage with a type mismatch. The full verdicts are in `kits/*/verdicts.json`. These were local runs of the checker, so the verdicts carry no signature.
