# BrainChain contract proofs

Lean proofs, checked by the Lean kernel against the bytes deployed on BrainChain mainnet, of who can pause BrainChain's task board. Through the GuardianGate, the owners' Safe can pause and unpause, the watcher can only pause, and only the Safe can replace the watcher. On the task board itself, only its guardian or its owner can change the paused flag, and only the owner can replace either of them.

The proofs are built on [Blanc](https://github.com/skbaek/blanc) by skbaek, which lifts deployed EVM bytecode into Lean and proves theorems about it, and on Blanc's EVM semantics, [Jaune](https://github.com/skbaek/jaune). Blanc is MIT licensed; its license is in `LICENSE-BLANC`. This repository holds our patches on top of Blanc commit `bdb2984`, a script that rebuilds and checks them from scratch, the statements as contract property kits for BrainChain's public checker, [lean-check](https://github.com/usebrainchain/lean-check), and the controls run alongside them.

```sh
./check.sh
```

## The contracts

Both contracts belong to BrainChain release 3.6.0 on BrainChain mainnet (chain 274663, RPC `https://rpc.usebrainchain.com`). Neither is a proxy.

| Contract | Address | Runtime | SHA-256 |
|---|---|---|---|
| GuardianGate | `0x3e5e23a5fF6548958ab3dDf42c51A59713cE550C` | 1,480 bytes | `3afb4a48cdac97d7ab4d728c09f1c20c107279c7e73c523db29b98dec9d7aac1` |
| TaskBoard | `0xf72857aABB25Fe1393b57d2356A090A7000ED13e` | 17,313 bytes | `f6b5c6254c9462c1f08fba8cc04eabcdb742d84eea66709d56d14fefc321b7ea` |

The gate sits in the guardian seat of the task board and of the decision executor. Its bytes fix the owners' Safe, `0xdFeFbdBF680568e8DC44abbbd657c0701964cC8c`, as the immutable `safe`; storage slot 0 holds the watcher, an agent with its own key. The task board keeps its owner in slot 4 and packs its guardian and its `paused` flag into slot 5. While the board is paused, no new task can be posted and no decision of the brain is applied; delivery, disputes and settlement keep working.

Blanc's lifter turns each runtime into a certificate (23 entries for the gate, 248 for the board), which the kernel checks against the bytes (`cert_check`, `jumps_ok`). Every theorem is stated over Jaune's execution of the bytes themselves. The Solidity source plays no part in the proofs; `scripts/rebuild.sh` shows that [usebrainchain/brainchain](https://github.com/usebrainchain/brainchain) at tag `v3.6.0`, built with solc 0.8.24, gives the same bytes once the immutables are filled in, up to the metadata hash.

Who holds each seat is a matter of storage, which the theorems leave open. `scripts/seats.sh` reads it. At block 6296 the board's guardian is the gate, the board's owner is the decision executor (`0x0eDd6c7dC362BC8ee4601A09d72eB7c651FcD88f`), whose changes run only after a timelock, and the watcher is `0xc29d469ad0b802b8cf65e1c38fccf1428bcbab13`.

## Premises

Every theorem except the two storage-write theorems is about one execution frame `F` running a contract's certified code, and assumes:

1. `F` starts at pc 0 of the certified bytes (`F.sevm.code = code`) with an empty stack and empty memory. Every fresh call frame starts this way.
2. The first four bytes of calldata are the entry point's selector. The rest of the calldata is unconstrained.
3. The frame finishes normally (`F.exn = .ok post`). A frame that ends in `REVERT` or an exceptional halt has no such result.
4. The fork is one Blanc covers: Prague, Osaka, BPO1 or BPO2.

The storage-write theorems are about every `SSTORE` step on the same-frame chain of a frame that starts at pc 0 of the certified bytes, on a covered fork, whether or not that frame later reverts.

Nothing is assumed about the caller, the call value, the contract's storage or the rest of the world.

## Theorems

"The watcher", "the guardian" and "the owner" are the addresses in the storage the frame starts with: slot 0 of the gate, the low 20 bytes of slot 5 and slot 4 of the board. "The Safe" is the gate's immutable. All names are in the namespace `Blanc.Lift.BrainChain`. `CLAIMS.md` gives the file and line of each statement.

| Contract | Lean name | Entry point | If a run of the entry point succeeds, then |
|---|---|---|---|
| gate | `Gate.setPaused_requires_safe_or_watcher` | `setPaused(bool,string)` | the caller is the Safe, or the `paused` argument is nonzero and the caller is the watcher |
| gate | `Gate.unpause_requires_safe` | `setPaused(bool,string)` with `paused` zero | the caller is the Safe |
| gate | `Gate.veto_requires_safe_or_watcher` | `veto(uint256,string)` | the caller is the Safe or the watcher |
| gate | `Gate.setWatcher_requires_safe` | `setWatcher(address)` | the caller is the Safe |
| board | `Board.setPaused_requires_guardian_or_owner` | `setPaused(bool)` | the caller is the guardian or the owner |
| board | `Board.setGuardian_requires_owner` | `setGuardian(address)` | the caller is the owner |
| board | `Board.setOwner_requires_owner` | `setOwner(address)` | the caller is the owner |

| Contract | Lean name | For every `SSTORE` a frame running the bytes executes |
|---|---|---|
| gate | `Gate.storage_writes` | it writes slot 0, the frame's selector is `setWatcher(address)` and its caller is the Safe |
| board | `Board.pausedWord_writes` | if it writes slot 5, the frame's selector is `setPaused(bool)`, `setGuardian(address)` or `post(uint128,uint64,bytes32,string)`, or the slot is one the call computed with Keccak-256 from its own calldata and it came out as 5 |
| both | `Gate.cert_check`, `Gate.jumps_ok`, `Board.cert_check`, `Board.jumps_ok` | the certificate, its jump destinations included, checks against the deployed bytes |

The `paused` argument is the calldata word at offset 4, as the ABI decoder reads it; the decoder also requires it to be 0 or 1.

Read together: through the gate, a pause needs the Safe or the watcher and an unpause needs the Safe; the gate writes nothing but the watcher, and only for the Safe. On the board, the paused flag changes only in `setPaused`, called by the guardian or the owner, or in `setGuardian`, called by the owner (which rewrites the guardian bytes of the same slot). `post` stays in the list because it writes the new task's record at slots computed from the task counter in storage, which the write-site certificate does not resolve; in the source those slots are fields of a mapping entry, addressed by Keccak-256 like the last case.

## What is not covered

- **Who holds the seats.** The theorems say which seat a call needs. Which address sits in each seat is storage, read by `scripts/seats.sh`, and can change through the entry points the theorems cover.
- **The executor's own path to the board.** The board's owner is the decision executor, which can call `setPaused` through a queued change after its timelock. Which changes the executor will run is the subject of the next set of proofs.
- **What the call does after its check.** No theorem says what a successful call writes, apart from the two storage-write theorems, or that the gate passes the same `paused` value on to the board.
- **Liveness.** No theorem says an authorised call succeeds. `tests/` runs the deployed gate bytes in Foundry: the Safe can unpause; a stranger and the watcher cannot.
- **Other frames.** Each theorem is about one frame. A write to the board's storage from a frame that runs other code, which only a `DELEGATECALL` or `CALLCODE` from the board itself could create, is not covered; the board's certificate contains neither instruction.
- **The chain.** BrainChain is an Arbitrum Orbit chain. Reading the theorems as statements about it assumes it executes these opcodes as the modelled Ethereum forks do.

## How it was checked

- **No `sorry` and no new axioms.** `check.sh` prints `#print axioms` for each of the 13 theorems in `lean/Axioms.lean`, fails on any axiom beyond `propext`, `Classical.choice` and `Quot.sound`, and scans every module the patches add for `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `axiom`, `opaque` and `unsafe`.
- **Kernel replay.** Every module the patches add is replayed declaration by declaration with `leanchecker`.
- **Exact statements.** `lean/Claims.lean` restates every theorem and every definition its statement unfolds to, and `check.sh` elaborates it against the fresh build, so a weakened statement fails.
- **The bytes are the chain's.** `check.sh` prints the certified bytes from Lean, hashes them and compares them with `eth_getCode` on chain 274663.
- **Statement mutants.** Twelve copies of the proof modules, each with one change to what a theorem states and the original proofs, were elaborated: the Safe's address moved by one, the watcher, owner or guardian read from the wrong slot, a selector swapped, a seat dropped from a conclusion or swapped for another. Every copy was rejected (`controls/statement-mutants.py`).
- **A bytecode mutant.** A copy of the gate's bytes with one opcode changed, so that `setPaused` lets any caller through, still yields a checked certificate, and the proof of `setPaused_requires_safe_or_watcher` fails on it (`controls/gate-unpause-mutant.sh`). A Foundry run shows the statement is false for those bytes: a stranger can unpause (`tests/`).
- **BrainChain's checker.** Each theorem was also submitted to lean-check as a contract property task against a kit that pins the chain, the address and the code hash; the verdicts are in `kits/`.

## Running the check

`./check.sh` needs a Linux machine with git, curl and one of perl, xxd or python3. It installs elan if `elan` is not on the path, fetches Blanc at `bdb2984` from its author's repository, applies `lean/patches`, confirms the result is commit `89ba95d`, fetches the Mathlib cache, builds the BrainChain modules and runs the checks above. The only calls to BrainChain are reads: `eth_chainId` and `eth_getCode` on `https://rpc.usebrainchain.com` (set `RPC_URL` to use another node).

`VERIFIED.md` records a run: about 6 minutes on 8 cores with the toolchain and Mathlib cache already downloaded. `SKIP_REPLAY=1` skips the kernel replay. `REPLAY_JOBS` sets how many modules are replayed at once (default 4). A second run reuses `work/`.

`controls/` holds the statement mutants and the bytecode mutant; run them from `work/blanc` after a check. `tests/` holds the Foundry run of the deployed gate bytes and the mutant (`forge test` in `tests/`). `scripts/rebuild.sh` rebuilds the contracts from source and compares them with `onchain/`; `scripts/seats.sh` reads the seats.

## Checking with lean-check

`kits/gate` and `kits/board` are contract property kits in [lean-check](https://github.com/usebrainchain/lean-check)'s format 2. Each pins the chain, the contract's address and code hash, the Lean model (Blanc `bdb2984` plus `lean/patches`) and `Challenge.lean`, the statements a proof can target. With lean-check v0.2.0 checked out beside this repository:

```sh
host/admit-kit.sh ../brainchain-contract-proofs/kits/gate/kit.json ../brainchain-contract-proofs/kits/gate gate-kit
RPC_URL=https://rpc.usebrainchain.com host/run-kit-check.sh gate-kit \
  BrainChainKit.Gate.unpause_requires_safe ../brainchain-contract-proofs/kits/gate/solutions/unpause_requires_safe.lean
```

`kits/*/verdicts.json` records the checker's answer for every theorem.

## Layout

| Path | Contents |
|---|---|
| `check.sh` | the one-command check |
| `lean/patches/` | three commits on top of Blanc `bdb2984`, as `git format-patch` output |
| `lean/Claims.lean` | the exact statements, pinned |
| `lean/Axioms.lean` | `#print axioms` for every headline theorem |
| `lean/CodeHex.lean` | prints the certified bytes |
| `onchain/` | the deployed runtimes |
| `kits/` | the lean-check kits, their solutions and verdicts |
| `controls/` | statement mutants and the bytecode mutant |
| `tests/` | the Foundry run of the deployed gate bytes and the mutant |
| `scripts/` | the source rebuild and the seat reader |
| `CLAIMS.md` | each claim and the file and line of its Lean statement |
| `VERIFIED.md` | a recorded run of `check.sh`, the controls and the checker |

## Licenses

| Files | License |
|---|---|
| Everything we wrote: `check.sh`, `lean/` (the patches included), `kits/`, `controls/`, `tests/`, `scripts/` and the documentation | MIT, `LICENSE` (Copyright (c) 2026 BrainChain) |
| Blanc, which `check.sh` fetches and the patches apply to | MIT, `LICENSE-BLANC` (Copyright (c) 2024 skbaek) |

## Why patches on Blanc

The Lean work is three commits on top of Blanc. Publishing them as patches keeps everything we wrote in one reviewable diff, and the check fetches Blanc itself from its author's repository by commit hash. Applying the patches with their recorded author and dates rebuilds commit `89ba95daed787837c8424a63897c4d68b8b7b3a8` hash for hash, and `check.sh` stops if it does not.
