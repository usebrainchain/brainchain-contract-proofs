# A recorded run

`./check.sh`, the controls and BrainChain's checker, run on 1 December 2026 on an x86-64 Linux machine (Ubuntu 24.04.5, 8 vCPUs, 30 GB of memory) against BrainChain mainnet at block 6296. Home paths are shortened to `~`.

## check.sh

`./check.sh` passed at commit `80c99ce` of this repository in 5 min 49 s, in a fresh `WORK` directory: Blanc fetched from its author's repository, the three patches applied, every Blanc and BrainChain module the theorems need built from source. The Lean toolchain and the Mathlib cache were already on the machine, so their downloads (about 1.5 minutes on a first run) are not in the figure. The patches rebuilt Blanc commit `89ba95daed787837c8424a63897c4d68b8b7b3a8` hash for hash (tree `f0ab2b69`). The largest single process reached 6.2 GB.

All 13 theorems in `lean/Axioms.lean` depend on `[propext, Classical.choice, Quot.sound]` and nothing else.

```

== host
cores 8, memory 30 GB, free disk 27 GB under ~/cp/work

== sources: Blanc bdb298483ac6cf82e70732df378aa8b443f7ec1c plus lean/patches
89ba95d brainchain: who can pause the task board, through the gate and on the board
cb29454 lift: register the guardian gate and task board runtimes of brainchain 3.6.0
92088ee lift: skip jumpdest bytes in the cbor trailer when scanning opcodes
HEAD 89ba95daed787837c8424a63897c4d68b8b7b3a8; toolchain leanprover/lean4:v4.35.0, dependency pins unchanged from Blanc
-- 3s

== lean toolchain
elan 4.4.0 (3cc76985a 2026-11-18)
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
-- 0s

== mathlib cache
Decompressed 9030 already-cached file(s)
Completed successfully in 23606 ms!
-- 64s

== build the BrainChain modules (log: ~/cp/work/logs/build.log)
Build completed successfully (1211 jobs).
-- 126s

== trust surface: no sorry, admit, native_decide, implemented_by, extern, axiom, opaque or unsafe
25 Lean modules added by the patches, plus lean/Claims.lean: clean
-- 0s

== the certified bytes are the deployed contracts
gate: certified bytes 1480, sha256 3afb4a48cdac97d7ab4d728c09f1c20c107279c7e73c523db29b98dec9d7aac1
gate: eth_getCode(0x3e5e23a5fF6548958ab3dDf42c51A59713cE550C) on chain 274663 is identical
board: certified bytes 17313, sha256 f6b5c6254c9462c1f08fba8cc04eabcdb742d84eea66709d56d14fefc321b7ea
board: eth_getCode(0xf72857aABB25Fe1393b57d2356A090A7000ED13e) on chain 274663 is identical
-- 2s

== exact statements (lean/Claims.lean)
26 pinned statements match the theorems
-- 2s

== axioms (lean/Axioms.lean)
13 theorems, none beyond propext, Classical.choice and Quot.sound
-- 2s

== kernel replay with leanchecker (25 modules, 4 at a time)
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
ok   Blanc.Lift.BrainChain.Gate.Cert
ok   Blanc.Lift.BrainChain.Gate.Check
ok   Blanc.Lift.BrainChain.Gate.Guards
ok   Blanc.Lift.BrainChain.Gate.Jumps
ok   Blanc.Lift.BrainChain.Gate.Writes
ok   Blanc.Lift.BrainChain.GateWs.Ann
ok   Blanc.Lift.BrainChain.GateWs.Check
ok   Blanc.Lift.BrainChain.GateWs.Check0
ok   Blanc.Lift.BrainChain.Walk
-- 150s


PASS: 13 theorems about BrainChain contracts on chain 274663, on bytes identical to the chain, in 5 min 49 s
```

## Controls

Run from `work/blanc` after the check.

`python3 -I controls/statement-mutants.py`: 12 of 12 rejected.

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
12 of 12 statement mutants rejected
```

`bash controls/gate-unpause-mutant.sh`: the mutant (sha256 `8fa7a448ea9cdeb597da6fa9571d5a401748e4e4316c4bb16883eaf1ed4a64cf`) yields a certificate that checks against its bytes; the proof of `setPaused_body`, on which `setPaused_requires_safe_or_watcher` rests, fails on it (lines 284 to 314 of the copied `Gate/Guards.lean`: the branch fact it needs is no longer the one the bytes give).

`forge test` in `tests/` (Foundry 1.8.1, solc 0.8.24): 4 of 4 pass. The deployed gate bytes refuse an unpause by a stranger and by the watcher and accept it from the Safe; the mutant accepts it from a stranger.

## The source and the seats

`scripts/rebuild.sh`: usebrainchain/brainchain at `v3.6.0`, built with solc 0.8.24, gives 1,480 and 17,313 bytes, identical to `onchain/` once the immutables are filled in, metadata aside.

`scripts/seats.sh` at block 6296: the gate's watcher is `0xc29d469ad0b802b8cf65e1c38fccf1428bcbab13`, the board's guardian is the gate, its paused flag is 0, its owner is the decision executor, and the executor's guardian is the gate.

## lean-check

lean-check v0.2.0 (`664b45a`), its kit image built from `kit/Dockerfile`, `RPC_URL=https://rpc.usebrainchain.com`. Both kits were admitted: the chain returned the pinned bytes at block 6296, the model rebuilt head `89ba95d` and tree `f0ab2b69`, its 25 changed modules and `Challenge.lean` replayed through the kernel, and the reference solution passed. Admitting the gate kit took 9 minutes (Mathlib cache 88 s, build 279 s, kernel replay 157 s); the board kit reused the built model and took 3 minutes.

Every theorem was then checked as a delivery in a fresh container without network. All nine were accepted, each in about 16 seconds, with the axioms `propext`, `Classical.choice` and `Quot.sound`:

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

A control delivery that offers `setWatcher_requires_safe` as a proof of `veto_requires_safe_or_watcher` was rejected at the `compile proof` stage with a type mismatch. The full verdicts are in `kits/gate/verdicts.json` and `kits/board/verdicts.json`. These were local runs of the checker, so the verdicts carry no signature.
