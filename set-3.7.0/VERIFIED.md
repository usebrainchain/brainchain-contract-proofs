# Contract set 3.7.0: a recorded run

`SET=3.7.0 ./check.sh`, `SET=3.6.0 ./check.sh`, the controls and BrainChain's checker, run on 21 December 2026 on an x86-64 Linux machine (Ubuntu 24.04, 8 vCPUs, 30 GB of memory) against the set's BrainChain testnet deployment (chain 274630, deployed in blocks 10444 to 10469, read at block 10699). Times are UTC. Home paths are shortened to `~`.

## 23 December 2026: the payment and verdict theorems restated

`SET=3.7.0 ./check.sh` passed at `PROOF_HEAD` `5ddc088` (twenty-five patches) in 7 min 44 s on an x86-64 Linux machine with 8 vCPUs and 30 GB of memory, in a new `WORK` directory: the five certified runtimes identical to `eth_getCode` on chain 274630, all 182 pinned statements elaborated, the axioms of all 78 theorems in `lean/Axioms.lean` printed (67 about the contracts and 11 in `Board/Premises.lean`), each `[propext, Classical.choice, Quot.sound]` or fewer, and 105 modules replayed by `leanchecker`. The build reused Lake's artifact cache from earlier builds of the same sources on that machine; the kernel replay checks every declaration of those modules again. `SET=3.6.0 ./check.sh` on the same sources: PASS in 4 min 23 s, 47 theorems, 103 pinned statements, 66 modules replayed, the three mainnet runtimes identical to `eth_getCode` on chain 274663.

Seventeen theorems took a reply premise that bounded every reply the model allows from any machine state: the nine payment theorems carried over from set 3.6.0, `rule_pays_only_verified`, `ruleAppeal_pays_only_verified` and the six verdict theorems. `Board.runFree_replies_refuted` proves that premise false for every frame below the call-depth limit, so on such frames those statements held without saying anything. The payment theorems now take `CallReplies R N`, the bound for the `CALL` and `STATICCALL` nodes of the frame's own run before the call in question, and read their flags and the bounty at nodes of that run (`RunNode`). The verdict theorems take `FrameStaticReplies F`, the bound for the frame's own `STATICCALL`s, and name the call to address 1 as a node of the frame's run answered from that node's world (`StaticReply`), where they had named an answer from a world nothing tied to the run. `Board.reply_ecrecover` adds that this answer is the precompile's output whenever address 1 carries no EIP-7702 delegation in that world, and `Board.empty_code_undelegated` that an account without code carries none. `req148F_returned` names its three reads as lifted steps (`StaticStep`). `Board/Premises.lean` shows the Keccak-256 slot premises hold for task 1, decision 1, change 1 and the slasher entry of address 1. The new reply premises are about the frame's own run, so unlike the old ones they hold of every run whose replies are short; `replies_witness` and `frameReplies_of_staticFree` give the simplest cases.

No other statement about an external call depends on the callee's code. The token transfers are stated as the `CALL` the board makes (target, calldata, value), the DecisionLog reads as the reply a node of the run received, and neither claims what code answered; the one statement that does, the ECRECOVER answer, now carries the delegation condition.

Statement mutants (`python3 -I <repo>/set-3.7.0/controls/statement-mutants.py`, 23 December, from the `5ddc088` tree): the 80 of the 152 whose module this change touched, or imports one it touched, 80 of 80 rejected. They include S101 to S108 of set 3.6.0 carried to these modules and six new ones: S147 to S149 claim the signer's, the digest's and the worker's ECRECOVER reply on the run from the final node to itself, S150 cuts the reply premise of the verified rulings back to the frame's first node, S151 reads their accepted flag after the call, and S152 drops the delegation condition from `reply_ecrecover`. Sixteen fall to the elaborator's budget rather than to a type error: S049, S053, S056, S062, S063, S079, S082, S083, S084, S088, S089, S094 and S142 to the heartbeat limit, S061, S092 and S143 to the recursion limit. The other 72 target modules this change leaves as they were and were rejected in the run of 21 December below, under their earlier numbers.

BrainChain's checker, 23 December: lean-check v0.3.1 (`4f58506`), its kit image built from `kit/Dockerfile`, `RPC_URL=https://rpc.testnet.usebrainchain.com`. The TaskBoard kit now states the eighteen restated theorems (the seventeen above and `req148F_returned`) and pins the twenty-five-patch model (head `5ddc088`, tree `92b8b798`; patches read from this repository at commit `233f24b`), kit `b624488c…2ba3`. Its admission took 834 s (Mathlib cache 67.6 s, build 503.4 s, challenge 3.0 s, kernel replay 236.0 s over 52 modules) and read the board's bytes at block 10699, equal to the certified code. All 39 of the kit's theorems were then checked as deliveries in a fresh container without network: 39 of 39 accepted, each in 19.8 to 21.2 s, with `propext`, `Classical.choice` and `Quot.sound` only (`kits/board/verdicts.json`, local and unsigned). A control delivery that offers `proveVerdict_requires_signer` as a proof of `proveVerdict_signed_accepting` was rejected with a type mismatch. The gate, executor, DecisionLog and WorkerStaking kits keep their model at `ea0cea0`: none of their statements changed, and their verdicts below stand.

The record below, from 21 December, is of the statements before this change.

## check.sh

`SET=3.7.0 ./check.sh` passed at `PROOF_HEAD` `ea0cea0` in 7 min 3 s, in a new `WORK` directory: Blanc fetched from its author's repository and the twenty-three patches applied (an earlier run in the same directory fetched and patched the sources; the run below reused them), every module the set's theorems need built, the five certified runtimes compared with `eth_getCode` on chain 274630, all 165 pinned statements elaborated, the axioms of all 67 theorems printed, and the 102 modules those theorems rest on replayed by `leanchecker`. The build reused Lake's artifact cache on that machine (the modules had been built there that day); the kernel replay checks every declaration of those modules again from the built files.

All 67 theorems in `set-3.7.0/lean/Axioms.lean` depend on `[propext, Classical.choice, Quot.sound]` and nothing else.

`SET=3.6.0 ./check.sh` on the same patches and sources (the 3.6.0 proofs are unchanged by the 3.7.0 patches): PASS in 4 min 9 s, 42 theorems, 93 pinned statements, 63 modules replayed, the three mainnet runtimes identical to `eth_getCode` on chain 274663.

The per-theorem axiom lines and the per-module replay lines are left out below; each axiom line reads `[propext, Classical.choice, Quot.sound]` and each replay line `ok`.

```
== host
cores 8, memory 30 GB, free disk 36 GB under ~/cp/w370h

== sources: Blanc bdb298483ac6cf82e70732df378aa8b443f7ec1c plus lean/patches
reusing ~/cp/w370h/blanc
ea0cea0 brainchain: set 3.7.0 verdict path: a rule-graded task needs the verdict signer's signature on an accepting verdict
2d92a8a brainchain: set 3.7.0 board payment rule, settlement through the held flag
38888ce brainchain: set 3.7.0 control, decision log freshness, executor and worker staking
df3fce0 lift: register the runtimes of brainchain contract set 3.7.0 on testnet: guardian gate, task board, decision executor, decision log and worker staking
0cfa8e9 brainchain: an appealed ruling pays only as the DecisionLog's second record for the task says
2486a62 brainchain: a ruling pays only as the DecisionLog's record for the task says
7394caf brainchain: an appealed ruling pays the bond and settles only as the appeal record and the task allow
5763e3d brainchain: a ruling settles the task only by its flag and bounty, and an appeal bond goes to one of four addresses
b67373d brainchain: the board's ruling check only reads, and when it returns it leaves memory in a known shape
b6d5c2b brainchain: every status of a task from 1 to 9 pays only as its stored flag allows
54254d4 brainchain: an appealed task pays its bond to the appellant, then settles by the ruling flag
8cff376 brainchain: a ruled task settles to a refund or a payment by the ruling flag
8b71aa8 brainchain: a graded or disputed task settles to a refund or a payment by its accepted flag
5397279 brainchain: a settled task with payment reaches the fee and payee transfers
d4ee46e brainchain: the safe-transfer helper returns with a bounded free pointer
15728d9 brainchain: a task finalized after its deadline refunds the poster
01477ae brainchain: the safe-transfer helper makes a token transfer call
63a8b91 brainchain: execute marks the change executed before its call
a8923b6 brainchain: who can veto or clear a veto at the executor, and when a change can run
a8774f9 lift: register the decision executor runtime of brainchain 3.6.0
89ba95d brainchain: who can pause the task board, through the gate and on the board
cb29454 lift: register the guardian gate and task board runtimes of brainchain 3.6.0
92088ee lift: skip jumpdest bytes in the cbor trailer when scanning opcodes
HEAD ea0cea0c0ea83eb9b394b988c664f06a59b58c1e; toolchain leanprover/lean4:v4.35.0, dependency pins unchanged from Blanc
-- 0s

== lean toolchain
elan 4.4.0 (3cc76985a 2026-11-18)
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
-- 0s

== mathlib cache
No files to download
Already decompressed 9031 file(s)
-- 24s

== build the BrainChain modules (log: ~/cp/w370h/logs/build.log)
Build completed successfully (1340 jobs).
-- 1s

== trust surface: no sorry, admit, native_decide, implemented_by, extern, axiom, opaque or unsafe
161 Lean modules added by the patches, plus the set's Claims.lean: clean
-- 0s

== the certified bytes are the deployed contracts
gate: certified bytes 1480, sha256 4866f234b628eb9ba3f575a6978ec2848e4fd26e9de6a6588baba37fb4b85f7e
gate: eth_getCode(0xf7A83eCF7DD352aB0ED7382d7355A1BEaA03a5d8) on chain 274630 is identical
board: certified bytes 21159, sha256 8bb2c9513e5cabea4c6691cf673e282a8c36ebc9bf519bc7cd937238d592c92a
board: eth_getCode(0xD20f72a752FbDb136111e5c443e0ED4F94471b49) on chain 274630 is identical
executor: certified bytes 10598, sha256 6de484c39cc490472f42ebb0c4c7997cd3b83562614fda0a21507cb6b29c21e1
executor: eth_getCode(0xfb8EEb3659083c65F465bc0b374135Fe84f39CB0) on chain 274630 is identical
log: certified bytes 6181, sha256 cd5c5ab567ed4c3c589f449c8d9c50f77fce4ea6eaf25470c2f0ca3eb29274d0
log: eth_getCode(0xe6AF592Bd28eF095E5bA16af09EFA03f7c5deE05) on chain 274630 is identical
staking: certified bytes 5703, sha256 1bab07e8b79e3480a6a8cc6afa9e2ac6e3e6e874172c110654e28d50db49e35c
staking: eth_getCode(0xb770D0dCAF48E463e37aa04651E82b9a442EA7F1) on chain 274630 is identical
-- 12s

== exact statements (set-3.7.0/lean/Claims.lean)
165 pinned statements match the theorems
-- 3s

== axioms (set-3.7.0/lean/Axioms.lean)
67 theorems, none beyond propext, Classical.choice and Quot.sound
-- 3s

== kernel replay with leanchecker (102 modules, 4 at a time)
-- 380s

PASS: contract set 3.7.0, 67 theorems about BrainChain contracts on chain 274630, on bytes identical to the chain, in 7 min 3 s
```

## Statement mutants

`python3 -I <repo>/set-3.7.0/controls/statement-mutants.py` copies a proof module, changes one thing a theorem states, keeps the proofs, and requires the copy to fail to elaborate. 138 of 138 were rejected:

- S001 to S130, 18:20 to 19:08: the 115 of 3.6.0 and the DecisionLog read against the final modules, the two 3.7.0 additions of the earlier run, and thirteen for the final set (`pausedWord_writes_posts` without `postRuleGraded`; the verdict signer's writes at slot 14 or without `setVerdictSigner`; `setVerdictSigner_requires_admin` with the DecisionLog moved by one or another `owner()` selector; `execute_marks_before_calls` with `CALL` only; the WorkerStaking owner read from slot 0, `setSlasher` by a slasher, `hold` by the owner, the slasher list at mapping slot 3, its writes without `setSlasher`, `frame_writes` naming `setSlasher`, and held entries at mapping slot 6). Two 3.6.0 mutants follow the restated theorems: S012 drops `setGuardian` from `pausedWord_writes_posts`, and S020 claims `STATICCALL` only on `execute_marks_before_calls`. These ran from a tree built at `01aae74`, an earlier head of this branch whose files are those of `ea0cea0` without the verdict modules.
- S131 to S138, 19:19 to 19:21, from `~/cp/w370h/blanc` at `ea0cea0`: the verdict path. The verdict signer read from slot 14, the signature recovered by precompile 2, the statement hash read from record word 9, the signed verdict a rejecting one, the domain's name and version swapped, the verified flag read from byte 0 (the held flag), a paying ruling claimed verified on every task, and the signed worker claimed for any worker id.

## Bytecode mutants

Each `set-3.7.0/controls/*-mutant.sh` changes one byte of a deployed runtime, lifts the mutant, checks that its certificate still checks, and requires the targeted proof to fail on it while a neighbouring proof still holds. All fifteen printed their expected failure (run from the `01aae74` tree, 18:26 to 19:16): `gate-unpause` (0x239), `execute-mark` (0x1912, `execute_marks_before_calls`), `transfer-selector` (0x4389), `refund-recipient` (0x30c8), `payee-slot` (0x3012), `accepted-flag` (0xabd), `ruled-flag` (0xc8d), `bond-recipient` (0x323d), `appealed-status` (0xcbb), `ruling-check` (0x3891), `rule-flag` (0x1753), `ruleappeal-flag` (0x1272), `log-answer-constant` (0x16c1), `log-appeal-answer` (0x11c6) and `log-age-bound` (0x1127 of the DecisionLog). The repository's `controls/log-fresh-mutant.sh` applies to the final DecisionLog unchanged (0xb57) and passed too.

`tests/test/LogControls.t.sol` runs the final DecisionLog and its two mutants in Foundry: 6 of 6 tests pass locally and against the testnet (`--fork-url https://rpc.testnet.usebrainchain.com`, block 10699), where the test also checks that the chain's code at `0xe6AF…eE05` is the embedded copy.

## BrainChain's checker

Each kit in `set-3.7.0/kits` was admitted with lean-check v0.2.0 (`host/admit-kit.sh`): the admission built the kit's model at Blanc `ea0cea0` and read the contract's bytes from chain 274630 at block 10699, equal to the certified code. Every solution was then checked with `host/run-kit-check.sh` in a fresh container with no network. Every one of the 67 theorems in `lean/Axioms.lean` is a task in one of the five kits, and all 67 of 67 solutions were accepted, each by the kernel and with `propext`, `Classical.choice` and `Quot.sound` only. The verdicts, with the admission record and each solution's SHA-256, are in `kits/*/verdicts.json`; they come from local runs and are not signed.

| Kit | Kit hash | Modules built | Admission | Accepted |
|---|---|---|---|---|
| GuardianGate | `e20eb87712a15902…` | 9 | 318 s | 7 of 7 |
| TaskBoard | `192bba907f2fc110…` | 50 | 840 s | 39 of 39 |
| DecisionExecutor | `345adba586bee647…` | 15 | 379 s | 7 of 7 |
| DecisionLog | `6e31225e77fb680b…` | 17 | 404 s | 5 of 5 |
| WorkerStaking | `4b4948f07991ae90…` | 18 | 387 s | 9 of 9 |
