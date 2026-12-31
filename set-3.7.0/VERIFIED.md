# Contract set 3.7.0: recorded runs

The newest record comes first. Times are UTC. Home paths are shortened to `~`.

## 31 December 2026: the mainnet WorkerStaking

Step 2 under "Mainnet" in `README.md`. The WorkerStaking the set keeps on mainnet, `0x1FD895474772081B20914839a9dD9042bCB60Ff0`, returned 5,322 bytes (SHA-256 `7f95b0237002593126eb06c660c56cc697d9a5f98beb7d5df3f6d292e84111c1`) from `eth_getCode` at block 10466 and at the latest block. Compiled from set 3.6.0's source (`src/flywheel/WorkerStaking.sol` at tag v3.6.0 of the contracts repository, solc 0.8.24, 200 optimizer runs, OpenZeppelin at the pinned `dbb6104`), the runtime is the same 5,322 bytes once its one immutable, the token (`0x1d909E933A7743b29e13387fB34cB29608c3833F`, four references), and the metadata hash are set aside.

Patch 0029 regenerates the staking certificate, its checks and its write-site annotations from those bytes (`scripts/lift/lift.py --registry ... --write --only brainchain-370-staking`; the registry entry's input is the mainnet runtime). The guard and write proofs keep their statements and name the mainnet certificate's nodes and entries: the 3.7.0 `stake`'s full-arrival check and its 256-bit subtraction helpers are gone, so two entries fewer (99), the `uint32` subtraction helper `release` calls is entry 65 at `0x1389`, and `hold`, `release` and `slash` start at entries 86, 97 and 79. The witness runs the mainnet address with the bridged $BRAIN as its token and the mainnet board as its slasher. `PROOF_HEAD` is `8b93189`.

`SET=3.7.0 ./check.sh` ran on one fresh AWS m7a.2xlarge (Ubuntu 24.04, 8 vCPUs, 30 GB) from this repository's branch `staking-mainnet`. The first run, 01:20 to 01:34, built every module but `Staking/Writes.lean`: the first port of its proofs matched some entries by code offset alone, and two entries can share an offset. With the entries matched by offset, frame and return count, the write proofs and the staking witness built in 42 s on that machine's tree. The second run, from a new work directory at 01:38, passed in 11 min 43 s: the build reused Lake's artifact cache (1,367 jobs, 2 s), the five certified runtimes, the WorkerStaking among them, are identical to `eth_getCode` on chain 274663, 284 pinned statements match, the 173 axiom reports name only `propext`, `Classical.choice` and `Quot.sound` (24 of them staking theorems), and `leanchecker` replayed the 119 modules in 628 s. The statement mutants for the staking theorems, S132 to S138, run from that tree at 01:51, were all rejected, with the same errors as on the testnet tree. The instance, its key pair and its security group were removed at 01:52.

### BrainChain's checker

All five kits were admitted again on 31 December with lean-check v0.3.1 (commit `4f58506`), whose kit image was built on BrainChain's checker host from its `kit/Dockerfile` (`sha256:cbd6af2586b05e1358d5ec699cab3db5df80a4d7387d41387735eb7bf5211fad`). The kit image behind the admissions of 29 and 30 December had been built on 29 November from an earlier lean-check, so those records name the wrong checker; v0.3.1 also reads a kit's results from the compiled constants (lean-check #6). Each admission built the kit's model and read the contract's bytes from chain 274663 at block 10466, equal to the certified code: Blanc `679d623` for the gate, executor, log and board kits, whose kit hashes are unchanged, and `8b93189` for the staking kit, which names the mainnet WorkerStaking. Every solution was then checked with `host/run-kit-check.sh` in a fresh container with no network, and all 67 were accepted by the kernel with `propext`, `Classical.choice` and `Quot.sound` only. The checker at `lean-check.usebrainchain.com` serves the five kits by their kit hashes since 03:53. The verdicts, with the admission records and each solution's SHA-256, are in `kits/*/verdicts.json`; they come from local runs and are not signed. Admissions ran from 02:14 to 03:51.

| Kit | Kit hash | Admission | Accepted |
|---|---|---|---|
| GuardianGate | `4361f311a25031f2…` | 321 s | 7 of 7 |
| TaskBoard | `dac3e109f30a3a9b…` | 840 s | 39 of 39 |
| DecisionExecutor | `35ae606333c093c3…` | 383 s | 7 of 7 |
| DecisionLog | `e7f45d709ddb9c1a…` | 411 s | 5 of 5 |
| WorkerStaking | `656cba7e4970e5c1…` | 389 s | 9 of 9 |

## 29 December 2026: mainnet

`SET=3.7.0 ./check.sh` against the testnet deployment, `scripts/set370-mainnet.sh`, `SET=3.7.0 ./check.sh` against the mainnet deployment and the controls, run in that order on 29 December 2026 from 00:26 to 02:15 on one fresh x86-64 Linux machine (AWS m7a.2xlarge, Ubuntu 24.04, 8 vCPUs, 30 GB of memory), from this repository at commit `e939e47`. The set was deployed on mainnet (chain 274663) on 28 December 2026, in blocks 10450 to 10466.

### check.sh

`SET=3.7.0 ./check.sh` first passed against the testnet deployment at `PROOF_HEAD` `0424a0c` in 24 min 55 s, in a new work directory: the Lean toolchain installed, Blanc fetched and the twenty-seven patches applied, the modules built (1,367 jobs in 765 s), the five certified runtimes identical to `eth_getCode` on chain 274630, 284 pinned statements matched, 173 theorems with no axiom beyond `propext`, `Classical.choice` and `Quot.sound`, and 119 modules replayed by `leanchecker`.

`scripts/set370-mainnet.sh` then read the four runtimes from chain 274663. Each was its testnet runtime with the mainnet values in its immutable windows, and no other byte differed; the DecisionLog has no immutables, and its bytes are the testnet ones. The script wrote the mainnet immutables into the proofs, pins, kit statements and statement mutants, moved the five callees of the witness runs (below) to their mainnet addresses, and added patch 0028 with `PROOF_HEAD` `679d6235b2cd354f2fa5a0433c3aa8b486cb636a`, whose patched Blanc tree is `00a679b0f58f92bf164f537d6479b3fde4932e1c`. Its changes to this repository are commit `4b09228`. Its output:

```
gate: 1480 bytes, the testnet code with its immutables
board: 21159 bytes, the testnet code with its immutables
executor: 10598 bytes, the testnet code with its immutables
log: 6181 bytes, the testnet code with its immutables
  immutable 8d4b5d7e287ddf83c440a19b2dd6037f58723660 on testnet is dfefbdbf680568e8dc44abbbd657c0701964cc8c on mainnet
  immutable d20f72a752fbdb136111e5c443e0ed4f94471b49 on testnet is a5645907327fe38667e3669f232bed4f146ac49b on mainnet
  immutable fb8eeb3659083c65f465bc0b374135fe84f39cb0 on testnet is d23c314dfb2f3b2fd759d38c16444837940ee641 on mainnet
  immutable c4ec72794bf3ce9ba1de4b38085464c2eb0cdcf2 on testnet is 8ebfece96c0aef7fd23425d846a302a552c8c451 on mainnet
  immutable e6af592bd28ef095e5ba16af09efa03f7c5dee05 on testnet is 664c6b5fd144b3f6faeaf3a8e61187382dcf6193 on mainnet
  immutable f9c01ea26d1a6b993df7692f7fafb1f51fe3acb8 on testnet is 221cf946f5d20c57b61d8af67bd4adcfd7bf6678 on mainnet
  immutable b770d0dcaf48e463e37aa04651e82b9a442ea7f1 on testnet is 1fd895474772081b20914839a9dd9042bcb60ff0 on mainnet
  8d4b5d7e287ddf83c440a19b2dd6037f58723660 -> dfefbdbf680568e8dc44abbbd657c0701964cc8c: 6 places in the proofs, pins, kit statements and statement mutants
  d20f72a752fbdb136111e5c443e0ed4f94471b49 -> a5645907327fe38667e3669f232bed4f146ac49b: 1 places in the proofs, pins, kit statements and statement mutants
  fb8eeb3659083c65f465bc0b374135fe84f39cb0 -> d23c314dfb2f3b2fd759d38c16444837940ee641: 1 places in the proofs, pins, kit statements and statement mutants
  c4ec72794bf3ce9ba1de4b38085464c2eb0cdcf2 -> 8ebfece96c0aef7fd23425d846a302a552c8c451: 3 places in the proofs, pins, kit statements and statement mutants
  e6af592bd28ef095e5ba16af09efa03f7c5dee05 -> 664c6b5fd144b3f6faeaf3a8e61187382dcf6193: 14 places in the proofs, pins, kit statements and statement mutants
  f9c01ea26d1a6b993df7692f7fafb1f51fe3acb8 -> 221cf946f5d20c57b61d8af67bd4adcfd7bf6678: 0 places in the proofs, pins, kit statements and statement mutants
  b770d0dcaf48e463e37aa04651e82b9a442ea7f1 -> 1fd895474772081b20914839a9dd9042bcb60ff0: 4 places in the proofs, pins, kit statements and statement mutants
  witness stakingAdr (World.lean): b770d0dcaf48e463e37aa04651e82b9a442ea7f1 -> 1fd895474772081b20914839a9dd9042bcb60ff0
  witness tokenAdr (World.lean): c4ec72794bf3ce9ba1de4b38085464c2eb0cdcf2 -> 8ebfece96c0aef7fd23425d846a302a552c8c451
  witness decisionsAdr (World.lean): e6af592bd28ef095e5ba16af09efa03f7c5dee05 -> 664c6b5fd144b3f6faeaf3a8e61187382dcf6193
  witness executorAdr (Gate.lean): fb8eeb3659083c65f465bc0b374135fe84f39cb0 -> d23c314dfb2f3b2fd759d38c16444837940ee641
  witness boardAdr (Gate.lean): d20f72a752fbdb136111e5c443e0ed4f94471b49 -> a5645907327fe38667e3669f232bed4f146ac49b
patch 0028-lift-contract-set-3.7.0-on-mainnet-its-deployed-runt.patch, PROOF_HEAD 679d6235b2cd354f2fa5a0433c3aa8b486cb636a
next: SET=3.7.0 WORK=<a fresh directory> ./check.sh, then set-3.7.0/README.md, "Mainnet"
```

`SET=3.7.0 ./check.sh` from a fresh work directory then passed against chain 274663 at `PROOF_HEAD` `679d623` in 21 min 19 s: Blanc fetched and the twenty-eight patches applied, every module the set's theorems need built, the certified runtimes of the gate, board, executor and log compared with `eth_getCode` on chain 274663, all 284 pinned statements elaborated, the axioms of all 173 theorems printed, and the 119 modules those theorems rest on replayed by `leanchecker`.

The 173 theorems are the 67 of the 21 December run; `Board.runFree_replies_refuted`, `Board.finalize_never_calls_status6` and `Board.finalize_never_calls_status7`; and 103 witnesses in `Blanc.Lift.BrainChain.Witness.V370`, runs of the certified bytes evaluated by the kernel that show each theorem's premises can all hold (`…_satisfiable`, `…_exercised`), and five calls a guard refuses, which revert (`…_reverts`). `set.sh` has no staking row on mainnet, so this run compared no staking bytes: 24 of the 173 theorems (the nine WorkerStaking theorems of `CLAIMS.md` and their fifteen witnesses) are about the testnet WorkerStaking, whose bytes the testnet run compared on chain 274630.

All 173 theorems in `set-3.7.0/lean/Axioms.lean` depend on `[propext, Classical.choice, Quot.sound]` and nothing else.

The per-theorem axiom lines and the per-module replay lines are left out below; each axiom line reads `[propext, Classical.choice, Quot.sound]` and each replay line `ok`.

```
== host
cores 8, memory 30 GB, free disk 136 GB under ~/m370b

== sources: Blanc bdb298483ac6cf82e70732df378aa8b443f7ec1c plus lean/patches
679d623 lift: contract set 3.7.0 on mainnet, its deployed runtimes and immutables
0424a0c brainchain: set 3.7.0 theorems' premises hold at once in runs of the deployed code
7e25910 brainchain: every theorem's premises hold at once in runs of the deployed code
5ddc088 brainchain: set 3.7.0 payments and verdicts bound only the frame's own replies
3f37890 brainchain: payments bound only the frame's own replies and read the run's own nodes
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
HEAD 679d6235b2cd354f2fa5a0433c3aa8b486cb636a; toolchain leanprover/lean4:v4.35.0, dependency pins unchanged from Blanc
-- 3s

== lean toolchain
elan 4.5.0 (36ddaff58 2026-11-30)
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
-- 0s

== mathlib cache
Decompressed 9030 already-cached file(s)
Completed successfully in 25877 ms!
-- 64s

== build the BrainChain modules (log: ~/m370b/logs/build.log)
Build completed successfully (1367 jobs).
-- 570s

== trust surface: no sorry, admit, native_decide, implemented_by, extern, axiom, opaque or unsafe
186 Lean modules added by the patches, plus the set's Claims.lean: clean
-- 0s

== the certified bytes are the deployed contracts
gate: certified bytes 1480, sha256 bf6ebbbb1fdc61e1d7d6fd02b0b07819006453d7ef873cec20e14f7203fe0b34
gate: eth_getCode(0xebb951bebb601058c07447fff843de52518b8d46) on chain 274663 is identical
board: certified bytes 21159, sha256 05535ed2a213b192b58c13f9ddc2d7c58478c6d59e51311bc622094a03becb2d
board: eth_getCode(0xa5645907327fe38667e3669f232bed4f146ac49b) on chain 274663 is identical
executor: certified bytes 10598, sha256 8c5d1c7725b01fac9c2ddbb1524d3aeb73b5b11614156d4a5fe39a8aaf65aafb
executor: eth_getCode(0xd23c314dfb2f3b2fd759d38c16444837940ee641) on chain 274663 is identical
log: certified bytes 6181, sha256 cd5c5ab567ed4c3c589f449c8d9c50f77fce4ea6eaf25470c2f0ca3eb29274d0
log: eth_getCode(0x664c6b5fd144b3f6faeaf3a8e61187382dcf6193) on chain 274663 is identical
-- 3s

== exact statements (set-3.7.0/lean/Claims.lean)
284 pinned statements match the theorems
-- 4s

== axioms (set-3.7.0/lean/Axioms.lean)
173 theorems, none beyond propext, Classical.choice and Quot.sound
-- 2s

== kernel replay with leanchecker (119 modules, 4 at a time)
-- 633s

PASS: contract set 3.7.0, 173 theorems about BrainChain contracts on chain 274663, on bytes identical to the chain, in 21 min 19 s
```

### Statement mutants

`python3 -I <repo>/set-3.7.0/controls/statement-mutants.py`, on the mainnet tree at `679d623`: 152 of 152 were rejected. S001 to S100 and S109 to S146 are the 138 of the 21 December run, ported to the restated statements where these changed. The fourteen new ones test the reply premises and the precompile premise: S101 to S105 and S150 bound the replies only up to the frame's first node (the graded and disputed walks, the combined walk, `rule`, the two by-record rulings, the verified rulings); S106, S107 and S147 to S149 place a reply the theorem reads at no node of the run; S108 claims the run-free reply premises refuted at every call depth; S151 reads a verified ruling's accepted flag after the call; S152 lets address 1 answer as the ECRECOVER precompile while it is delegated.

### Bytecode mutants

Each `set-3.7.0/controls/*-mutant.sh` changes one byte of a deployed runtime, lifts the mutant, checks that its certificate still checks, and requires the targeted proof to fail on it while a neighbouring proof still holds. On the mainnet tree, run four at a time, all sixteen printed their expected failure: the fifteen in `set-3.7.0/controls` and the repository's `controls/log-fresh-mutant.sh` on the DecisionLog. The proofs that failed: `gate-unpause` (the gate's guard proofs, `Guards.lean:284`, `:295`, `:314` and `:387`), `execute-mark` (`Marks.lean:142`), `transfer-selector` (`Transfer.lean:535`), `refund-recipient` (`Settle.lean:446`), `payee-slot` (`PaySettle.lean:234`), `accepted-flag` (`FinalizePay.lean:334` and `:648`), `ruled-flag` (`FinalizeRuled.lean:693`), `bond-recipient` (`Bond.lean:158`), `appealed-status` (`FinalizeAppealed.lean:286`), `ruling-check` (`Ruling.lean:536`), `rule-flag` (`RuleWalk.lean:284`), `ruleappeal-flag` (`AppealWalk.lean:139` and `:145`), `log-answer-constant` (`RulePaysLog.lean:283`), `log-appeal-answer` (`AppealLog.lean:368` and `:373`), `log-age-bound` (the DecisionLog's `Guards.lean:456`) and `log-fresh` (its `Guards.lean:393`).

### BrainChain's checker

The gate, board, executor and log kits in `set-3.7.0/kits` (commit `a52fd17`) name the mainnet addresses on chain 274663 at block 10466. Each was admitted with lean-check's `host/admit-kit.sh` on BrainChain's checker host on 29 and 30 December (the record said v0.2.0, but the kit image was built on 29 November from an earlier lean-check; see 31 December): the admission built the kit's model at Blanc `679d623` and read the contract's bytes from chain 274663 at block 10466, equal to the certified code. Every solution was then checked with `host/run-kit-check.sh` in a fresh container with no network, and all 58 were accepted by the kernel with `propext`, `Classical.choice` and `Quot.sound` only. The four kits were then registered with the checker at `lean-check.usebrainchain.com`, which serves each of them by its kit hash. The verdicts, with the admission records and each solution's SHA-256, are in `kits/*/verdicts.json`; they come from local runs and are not signed. The staking kit still names the testnet contract, and its verdicts are those of the 21 December run below.

| Kit | Kit hash | Admission | Accepted |
|---|---|---|---|
| GuardianGate | `4361f311a25031f2…` | 326 s | 7 of 7 |
| TaskBoard | `dac3e109f30a3a9b…` | 844 s | 39 of 39 |
| DecisionExecutor | `35ae606333c093c3…` | 384 s | 7 of 7 |
| DecisionLog | `e7f45d709ddb9c1a…` | 418 s | 5 of 5 |

## 21 December 2026: testnet

`SET=3.7.0 ./check.sh`, `SET=3.6.0 ./check.sh`, the controls and BrainChain's checker, run on 21 December 2026 on an x86-64 Linux machine (Ubuntu 24.04, 8 vCPUs, 30 GB of memory) against the set's BrainChain testnet deployment (chain 274630, deployed in blocks 10444 to 10469, read at block 10699). Times are UTC. Home paths are shortened to `~`.

### check.sh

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

### Statement mutants

`python3 -I <repo>/set-3.7.0/controls/statement-mutants.py` copies a proof module, changes one thing a theorem states, keeps the proofs, and requires the copy to fail to elaborate. 138 of 138 were rejected:

- S001 to S130, 18:20 to 19:08: the 115 of 3.6.0 and the DecisionLog read against the final modules, the two 3.7.0 additions of the earlier run, and thirteen for the final set (`pausedWord_writes_posts` without `postRuleGraded`; the verdict signer's writes at slot 14 or without `setVerdictSigner`; `setVerdictSigner_requires_admin` with the DecisionLog moved by one or another `owner()` selector; `execute_marks_before_calls` with `CALL` only; the WorkerStaking owner read from slot 0, `setSlasher` by a slasher, `hold` by the owner, the slasher list at mapping slot 3, its writes without `setSlasher`, `frame_writes` naming `setSlasher`, and held entries at mapping slot 6). Two 3.6.0 mutants follow the restated theorems: S012 drops `setGuardian` from `pausedWord_writes_posts`, and S020 claims `STATICCALL` only on `execute_marks_before_calls`. These ran from a tree built at `01aae74`, an earlier head of this branch whose files are those of `ea0cea0` without the verdict modules.
- S131 to S138, 19:19 to 19:21, from `~/cp/w370h/blanc` at `ea0cea0`: the verdict path. The verdict signer read from slot 14, the signature recovered by precompile 2, the statement hash read from record word 9, the signed verdict a rejecting one, the domain's name and version swapped, the verified flag read from byte 0 (the held flag), a paying ruling claimed verified on every task, and the signed worker claimed for any worker id.

### Bytecode mutants

Each `set-3.7.0/controls/*-mutant.sh` changes one byte of a deployed runtime, lifts the mutant, checks that its certificate still checks, and requires the targeted proof to fail on it while a neighbouring proof still holds. All fifteen printed their expected failure (run from the `01aae74` tree, 18:26 to 19:16): `gate-unpause` (0x239), `execute-mark` (0x1912, `execute_marks_before_calls`), `transfer-selector` (0x4389), `refund-recipient` (0x30c8), `payee-slot` (0x3012), `accepted-flag` (0xabd), `ruled-flag` (0xc8d), `bond-recipient` (0x323d), `appealed-status` (0xcbb), `ruling-check` (0x3891), `rule-flag` (0x1753), `ruleappeal-flag` (0x1272), `log-answer-constant` (0x16c1), `log-appeal-answer` (0x11c6) and `log-age-bound` (0x1127 of the DecisionLog). The repository's `controls/log-fresh-mutant.sh` applies to the final DecisionLog unchanged (0xb57) and passed too.

`tests/test/LogControls.t.sol` runs the final DecisionLog and its two mutants in Foundry: 6 of 6 tests pass locally and against the testnet (`--fork-url https://rpc.testnet.usebrainchain.com`, block 10699), where the test also checks that the chain's code at `0xe6AF…eE05` is the embedded copy.

### BrainChain's checker

Each kit in `set-3.7.0/kits` was admitted with lean-check v0.2.0 (`host/admit-kit.sh`): the admission built the kit's model at Blanc `ea0cea0` and read the contract's bytes from chain 274630 at block 10699, equal to the certified code. Every solution was then checked with `host/run-kit-check.sh` in a fresh container with no network. Every one of the 67 theorems in `lean/Axioms.lean` is a task in one of the five kits, and all 67 of 67 solutions were accepted, each by the kernel and with `propext`, `Classical.choice` and `Quot.sound` only. The verdicts, with the admission record and each solution's SHA-256, are in `kits/*/verdicts.json`; they come from local runs and are not signed.

| Kit | Kit hash | Modules built | Admission | Accepted |
|---|---|---|---|---|
| GuardianGate | `e20eb87712a15902…` | 9 | 318 s | 7 of 7 |
| TaskBoard | `192bba907f2fc110…` | 50 | 840 s | 39 of 39 |
| DecisionExecutor | `345adba586bee647…` | 15 | 379 s | 7 of 7 |
| DecisionLog | `6e31225e77fb680b…` | 17 | 404 s | 5 of 5 |
| WorkerStaking | `4b4948f07991ae90…` | 18 | 387 s | 9 of 9 |
