# BrainChain contract proofs

Lean proofs, checked by the Lean kernel against the bytes deployed on BrainChain mainnet, of who controls BrainChain's task board and its decision executor. Through the GuardianGate, the owners' Safe can pause and unpause the board, the watcher can only pause, and only the Safe can replace the watcher. On the board itself, only its guardian or its owner can change the paused flag, and only the owner can replace either of them. At the decision executor, only the guardian can veto a queued change, only the admin can clear a veto or replace the guardian, a change runs only while it is neither executed nor vetoed and only between its time lock's end and 14 days after, and it is marked executed before it makes its call. On BrainChain testnet, the DecisionLog of contract set 3.7.0 accepts a decision from the brain key only while that key's attestation is fresh, whenever attestation is open, and only its owner can set how long an attestation stays fresh, between 6 hours and 7 days.

The proofs are built on [Blanc](https://github.com/skbaek/blanc) by skbaek, which lifts deployed EVM bytecode into Lean and proves theorems about it, and on Blanc's EVM semantics, [Jaune](https://github.com/skbaek/jaune). Blanc is MIT licensed; its license is in `LICENSE-BLANC`. This repository holds our patches on top of Blanc commit `bdb2984`, a script that rebuilds and checks them from scratch, the statements as contract property kits for BrainChain's public checker, [lean-check](https://github.com/usebrainchain/lean-check), and the controls run alongside them.

```sh
./check.sh
```

## The contracts

All three contracts belong to BrainChain release 3.6.0 on BrainChain mainnet (chain 274663, RPC `https://rpc.usebrainchain.com`). None is a proxy.

| Contract | Address | Runtime | SHA-256 |
|---|---|---|---|
| GuardianGate | `0x3e5e23a5fF6548958ab3dDf42c51A59713cE550C` | 1,480 bytes | `3afb4a48cdac97d7ab4d728c09f1c20c107279c7e73c523db29b98dec9d7aac1` |
| TaskBoard | `0xf72857aABB25Fe1393b57d2356A090A7000ED13e` | 17,313 bytes | `f6b5c6254c9462c1f08fba8cc04eabcdb742d84eea66709d56d14fefc321b7ea` |
| DecisionExecutor | `0x0eDd6c7dC362BC8ee4601A09d72eB7c651FcD88f` | 10,011 bytes | `1eaf452b420dabde6aef8e313153336b61e1ba9126ece3e8473547c0885ba06f` |

The gate sits in the guardian seat of the task board and of the decision executor. Its bytes fix the owners' Safe, `0xdFeFbdBF680568e8DC44abbbd657c0701964cC8c`, as the immutable `safe`; storage slot 0 holds the watcher, an agent with its own key. The task board keeps its owner in slot 4 and packs its guardian and its `paused` flag into slot 5. While the board is paused, no new task can be posted and no decision of the brain is applied; delivery, disputes and settlement keep working.

The decision executor owns the board. It runs a change (a call to itself, the board or the model registry) only after the brain has adopted it in a recorded decision, the change has been queued and its time lock has passed; the guardian can veto it in the meantime. The executor keeps its guardian in slot 3 and fixes in its bytes the DecisionLog `0x53e0137e45C8bAc1018802aD36060cDda3B159F0`, whose `owner()` is the executor's admin. A queued change's record sits at `keccak256(id ‖ 7)`; its third word packs `eta`, the time the change may first run (low 8 bytes), and the flags `executed` (byte 8) and `vetoed` (byte 9).

Blanc's lifter turns each runtime into a certificate (23 entries for the gate, 248 for the board, 153 for the executor), which the kernel checks against the bytes (`cert_check`, `jumps_ok`). Every theorem is stated over Jaune's execution of the bytes themselves. The Solidity source plays no part in the proofs; `scripts/rebuild.sh` shows that [usebrainchain/brainchain](https://github.com/usebrainchain/brainchain) at tag `v3.6.0`, built with solc 0.8.24, gives the same bytes once the immutables are filled in, up to the metadata hash.

Who holds each seat is a matter of storage, which the theorems leave open. `scripts/seats.sh` reads it. At block 6301 the board's guardian is the gate, the board's owner is the decision executor, the executor's guardian is the gate, the watcher is `0xc29d469ad0b802b8cf65e1c38fccf1428bcbab13`, and the executor's admin is the admin timelock `0xB23F49390061B1E7Faf0F99B146E491Ee1574B1e`, on which the Safe proposes with a 48-hour minimum delay. The executor's own time lock is 48 hours.

### The DecisionLog of contract set 3.7.0 on testnet

| Contract | Chain | Address | Runtime | SHA-256 |
|---|---|---|---|---|
| DecisionLog | BrainChain testnet (274630, RPC `https://rpc.testnet.usebrainchain.com`) | `0x38143da17afAE4C994427744315348c904913B86` | 6,161 bytes | `9be40336fa099c9a7be8a6759878540e8f3661777a1783d00c2723ce9df8f76f` |

The DecisionLog records the brain's decisions. It keeps its owner in slot 0, the brain key in slot 2 and the attestation verifier in slot 6; slot 12 packs `attestedAt`, when the key was last vouched for (low 8 bytes), and `maxAttestationAge` (the next 8 bytes). While the verifier is set, `record` refuses every decision once the block time passes `attestedAt + maxAttestationAge`, with `AttestationTooOld()`; with the verifier at zero the key was named by the owner and the check does not apply. `setMaxAttestationAge` is the owner's, within 6 hours and 7 days.

The contract has no immutables, so the deployed runtime is exactly what solc produces. A solc 0.8.24 build (optimizer 200 runs, EVM cancun) of its source gives the same 6,161 bytes up to the CBOR metadata hash (`scripts/rebuild-log.sh <checkout>`; the build that deployed it matches byte for byte). The lifter turns it into a certificate of 122 entries and a write-site certificate (`LogWs`).

Readings, not theorems (`scripts/log-seats.sh`): at block 8006 the owner is the admin timelock `0x2b70BCf8Fe79E75f10a7DbF8D9ab6D63216f2273`, the attestation verifier is zero (attestation closed, so the freshness check is not in force yet), and slot 12 holds `maxAttestationAge` 90,000 seconds (25 hours), the constructor's default, unchanged since the deployment block 7981.

## Premises

Every theorem except the two storage-write theorems is about one execution frame `F` running a contract's certified code, and assumes:

1. `F` starts at pc 0 of the certified bytes (`F.sevm.code = code`) with an empty stack and empty memory. Every fresh call frame starts this way.
2. The first four bytes of calldata are the entry point's selector. The rest of the calldata is unconstrained.
3. The frame finishes normally (`F.exn = .ok post`). A frame that ends in `REVERT` or an exceptional halt has no such result.
4. The fork is one Blanc covers: Prague, Osaka, BPO1 or BPO2.

The storage-write theorems are about every `SSTORE` step on the same-frame chain of a frame that starts at pc 0 of the certified bytes, on a covered fork, whether or not that frame later reverts.

`execute_requires_open_change` has one more premise: the change record's third word is not slot 0. The executor reads it after its reentrancy guard has written slot 0, and only a Keccak-256 output of `2^256 - 2` would make the two the same.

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
| executor | `Executor.veto_requires_guardian` | `veto(uint256)` | the caller is the guardian |
| executor | `Executor.clearVeto_requires_admin` | `clearVeto(address,bytes4)` | a static call to the DecisionLog asking `owner()`, over the starting state, succeeds with at least 32 bytes whose first word is the caller's address |
| executor | `Executor.setGuardian_requires_admin` | `setGuardian(address)` | the same `owner()` answer |
| executor | `Executor.execute_requires_open_change` | `execute(id)` | in the starting storage, change `id`'s `executed` and `vetoed` flags are 0, and the block time is at least its `eta` and at most `eta + 1,209,600` seconds (14 days) |
| log | `Log.record_requires_fresh_attestation` | `record(uint8,bytes32,bytes32,bytes32,uint16,bytes32,string)` | in the starting storage, the attestation verifier is zero, or the block time is at most `attestedAt + maxAttestationAge`, whoever the caller is |
| log | `Log.setMaxAttestationAge_requires_owner_in_bounds` | `setMaxAttestationAge(uint64)` | the caller is the owner, and the age argument is at least 21,600 and at most 604,800 seconds |

| Contract | Lean name | For every external instruction a frame running `execute(id)` executes, whether or not the frame later succeeds |
|---|---|---|
| executor | `Executor.execute_marks_before_call` | it is a `CALL`, and the storage it runs over holds change `id`'s record word with `executed` set to 1 and every other byte as the frame found it (`markExecuted`) |

| Contract | Lean name | For every `SSTORE` a frame running the bytes executes |
|---|---|---|
| gate | `Gate.storage_writes` | it writes slot 0, the frame's selector is `setWatcher(address)` and its caller is the Safe |
| board | `Board.pausedWord_writes` | if it writes slot 5, the frame's selector is `setPaused(bool)`, `setGuardian(address)` or `post(uint128,uint64,bytes32,string)`, or the slot is one the call computed with Keccak-256 from its own calldata and it came out as 5 |
| log | `Log.freshWord_writes` | if it writes slot 12, the frame's selector is `setMaxAttestationAge(uint64)`, `setBrain(address)`, `attestBrain(bytes)` or `record(…)`, or the slot is one the call computed with Keccak-256 from its own calldata and it came out as 12 |
| all four | `cert_check`, `jumps_ok` in each namespace | the certificate, its jump destinations included, checks against the deployed bytes |

The `paused` argument, and the change `id`, is the calldata word at offset 4, as the ABI decoder reads it; for `paused` the decoder also requires it to be 0 or 1. The `owner()` conclusions have the form of the stock token proofs' role conclusions: they fix what the DecisionLog answers over the frame's starting state and say nothing about its code.

Read together: through the gate, a pause needs the Safe or the watcher and an unpause needs the Safe; the gate writes nothing but the watcher, and only for the Safe. On the board, the paused flag changes only in `setPaused`, called by the guardian or the owner, or in `setGuardian`, called by the owner (which rewrites the guardian bytes of the same slot). `post` stays in the list because it writes the new task's record at slots computed from the task counter in storage, which the write-site certificate does not resolve; in the source those slots are fields of a mapping entry, addressed by Keccak-256 like the last case.

## What is not covered

- **Who holds the seats.** The theorems say which seat a call needs. Which address sits in each seat is storage, read by `scripts/seats.sh`, and can change through the entry points the theorems cover.
- **That a change runs at most once, across history.** `execute_requires_open_change` says a change runs only while its `executed` flag is clear, and `execute_marks_before_call` that the run sets it before its call, so the call runs over storage in which a second `execute` of the same change cannot succeed. Two steps are not Lean theorems: that `executedOf (markExecuted w) = 1` for every word `w` (both are defined byte by byte; the step is a word fact about division and masks that the libraries here do not supply), and the history invariant that nothing clears the flag afterwards (`queue` writes only fresh records, under a counter). The same holds for a veto: the change's own `vetoed` flag is checked; that `veto` sets it and nothing clears it is not proved.
- **The veto by function.** `execute` also refuses a change whose function on its target a veto has shut (`vetoed[target][selector]`). That lookup runs on every path both execute theorems follow, but neither states anything about it: the selector is read from the stored calldata (short or long `bytes` encoding) by a routine (entry 65) the walks cross without following, so the slot looked up is not tied to the change's data.
- **The DecisionLog and the timelock.** The admin conclusions fix what the DecisionLog's `owner()` answers, whatever its code. That its owner is the admin timelock, and that the Safe proposes there with a 48-hour delay, are readings by `scripts/seats.sh`.
- **Payments on the board.** Which accounts a settled task pays is not proved; [Payments](#payments) says what a proof needs.
- **What the call does after its check.** No theorem says what a successful call writes, apart from the two storage-write theorems, or that the gate passes the same `paused` value on to the board.
- **That the stored age stays within bounds across history.** `setMaxAttestationAge` checks its argument (`Log.setMaxAttestationAge_requires_owner_in_bounds`), and slot 12 is written only by that function, `setBrain`, `attestBrain` and `record` (`Log.freshWord_writes`). Three steps are not Lean theorems: that `setBrain` and `attestBrain`, which rewrite slot 12 to renew `attestedAt`, keep the age bytes as they were; that `record`'s writes, at slots derived from the decision counter, never land on slot 12; and that the word `setMaxAttestationAge` writes holds the argument it checked. The constructor's default of 25 hours is a reading. `record`'s revert reason, `AttestationTooOld()`, is shown by the Foundry run, not by a theorem: an earlier check (the caller is the brain, the kind, the confidence) reverts first when it fails.
- **Liveness.** No theorem says an authorised call succeeds. `tests/` runs the deployed gate bytes in Foundry: the Safe can unpause; a stranger and the watcher cannot.
- **Other frames.** Each theorem is about one frame. A write to the board's storage from a frame that runs other code, which only a `DELEGATECALL` or `CALLCODE` from the board itself could create, is not covered; the board's certificate contains neither instruction.
- **The chain.** BrainChain is an Arbitrum Orbit chain. Reading the theorems as statements about it assumes it executes these opcodes as the modelled Ethereum forks do.

## Payments

The task board pays a bounty to the account that delivered the work only when the task's last grade or ruling accepted it, and refunds the poster otherwise. That is not proved here, either per entry point or as an invariant of the board's balance.

The statement form exists: `ReachKit.lean` walks a frame's prefix to any external instruction it executes, whether or not the frame later succeeds, and `execute_marks_before_call` is its first use. A payment theorem would say, for every `CALL` node of a `finalize`, `rule` or `ruleAppeal` frame whose target word is the token and whose input window starts with `transfer(address,uint256)`, which recipient and amount the window holds. What a proof still needs:

- the input window at the token `CALL`: SafeERC20 encodes `transfer(to, amount)` at the free pointer, which the staking contract's reply to `isWorkerId` has moved by an amount the reply chooses, so reading the window back needs the frame's memory bound (the gas premise of the stock token proofs' blocklist theorems) and reply-handling lemmas for that `STATICCALL` and for the `release` `CALL`;
- one walk per stored status for `finalize` (open, hired and submitted tasks refund; graded and disputed ones pay or refund on the stored `accepted` flag; ruled and appealed ones on the stored ruling, with the appeal bond on its own path), reading the task record's fields from their Keccak-addressed slots;
- for `rule` and `ruleAppeal`, which settle on the ruling they apply, the decoding of the DecisionLog `get()` reply that carries it.

The balance invariant needs all of that for every entry point, and a history argument across calls.

Proved so far, as supporting lemmas for the payment theorems (names in `CLAIMS.md`): the safe-transfer helper's call (`safeTransfer_call`) and its return, with the free pointer it leaves in range (`safeTransfer_returned`); a `finalize` of an open, hired or submitted task refunds the poster (`finalize_refunds_poster`); and the payment arm of a settlement, whose only token calls are the fee to the fee slot's address and the bounty less that fee to the payee slot's address (`settle_pay`). The last two lemmas assume that no reply to a call of the frame is 2^200 bytes or longer, which the EVM's gas rule enforces and the model does not. `finalize` is walked for graded, disputed and ruled tasks (`finalize_pays_graded`, `finalize_pays_disputed`, `finalize_pays_ruled`): every call is the release, the refund when the stored flag is zero, or the fee and payee transfers when it is not. Appealed tasks are walked too (`finalize_pays_appealed`): every call is the appeal bond's transfer to the appellant or one of the settlement's. The combining theorem `finalize_pays_on_acceptance` states all nine statuses at once (settled tasks make no call). The DecisionLog decoding, and with it the `rule` and `ruleAppeal` payment theorems, are not done.

## How it was checked

- **No `sorry` and no new axioms.** `check.sh` prints `#print axioms` for each of the 25 theorems in `lean/Axioms.lean`, fails on any axiom beyond `propext`, `Classical.choice` and `Quot.sound`, and scans every module the patches add for `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `axiom`, `opaque` and `unsafe`.
- **Kernel replay.** Every module the patches add is replayed declaration by declaration with `leanchecker`.
- **Exact statements.** `lean/Claims.lean` restates every theorem and every definition its statement unfolds to, and `check.sh` elaborates it against the fresh build, so a weakened statement fails.
- **The bytes are the chain's.** `check.sh` prints the certified bytes from Lean, hashes them and compares them with `eth_getCode` on chain 274663, and on chain 274630 for the testnet DecisionLog.
- **Statement mutants.** Twenty copies of the proof modules, each with one change to what a theorem states and the original proofs, were elaborated: the Safe's or the DecisionLog's address moved by one, a seat read from the wrong slot, a selector swapped, a seat dropped from a conclusion or swapped for another, the change record read from the wrong mapping or the wrong byte, the grace period shortened by a second, the executed mark moved to another byte, the external instruction named a `STATICCALL`. Every copy was rejected (`controls/statement-mutants.py`).
- **A bytecode mutant of the executor.** A copy of the executor's bytes with one byte changed, so that `execute` writes the record with `executed` left at 0, still yields a checked certificate and `execute_requires_open_change` still holds on it; the proof of `execute_marks_before_call` fails on it (`controls/execute-mark-mutant.sh`).
- **A bytecode mutant of the gate.** A copy of the gate's bytes with one opcode changed, so that `setPaused` lets any caller through, still yields a checked certificate, and the proof of `setPaused_requires_safe_or_watcher` fails on it (`controls/gate-unpause-mutant.sh`). A Foundry run shows the statement is false for those bytes: a stranger can unpause (`tests/`).
- **Two bytecode mutants of the DecisionLog.** A copy of its bytes with the zero test of the attestation verifier turned into `NOT` (byte `0xb57`), so that `record` skips the freshness check, and a copy with the minimum age lowered from 21,600 to 96 seconds (byte `0x1113`). Each still yields a checked certificate and leaves the other theorem standing; the proof it targets fails on it (`controls/log-fresh-mutant.sh`, `controls/log-age-bound-mutant.sh`). The Foundry run in `tests/` shows, against the testnet code, that the brain cannot record once the attestation is stale (`AttestationTooOld()`), can at the limit, and can when no verifier is set; that the owner can set 6 hours and 7 days and nothing outside them; and that each mutant lets through what the deployed bytes refuse.
- **BrainChain's checker.** Each theorem was also submitted to lean-check as a contract property task against a kit that pins the chain, the address and the code hash; the verdicts are in `kits/`.

## Running the check

`./check.sh` needs a Linux machine with git, curl and one of perl, xxd or python3. It installs elan if `elan` is not on the path, fetches Blanc at `bdb2984` from its author's repository, applies `lean/patches`, confirms the result is commit `63a8b91`, fetches the Mathlib cache, builds the BrainChain modules and runs the checks above. The only calls to BrainChain are reads: `eth_chainId` and `eth_getCode` on `https://rpc.usebrainchain.com` (set `RPC_URL` to use another node).

`VERIFIED.md` records a run: about 9 minutes on 8 cores with the toolchain and Mathlib cache already downloaded. `SKIP_REPLAY=1` skips the kernel replay. `REPLAY_JOBS` sets how many modules are replayed at once (default 4). A second run reuses `work/`.

`controls/` holds the statement mutants and the bytecode mutants; run them from `work/blanc` after a check. `tests/` holds the Foundry runs of the deployed gate and DecisionLog bytes and their mutants (`forge test` in `tests/`; add `--fork-url https://rpc.testnet.usebrainchain.com` to run the DecisionLog against the code the testnet returns). `TESTNET_RPC_URL` sets the testnet node `check.sh` reads. `scripts/rebuild-log.sh` and `scripts/log-seats.sh` do the same for the DecisionLog. `scripts/rebuild.sh` rebuilds the contracts from source and compares them with `onchain/`; `scripts/seats.sh` reads the seats.

## Checking with lean-check

`kits/gate`, `kits/board` and `kits/executor` are contract property kits in [lean-check](https://github.com/usebrainchain/lean-check)'s format 2. Each pins the chain, the contract's address and code hash, the Lean model (Blanc `bdb2984` plus `lean/patches`; the gate and board kits pin the first three patches, the executor kit all six) and `Challenge.lean`, the statements a proof can target. With lean-check v0.2.0 checked out beside this repository:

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
| `lean/patches/` | six commits on top of Blanc `bdb2984`, as `git format-patch` output |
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

The Lean work is six commits on top of Blanc. Publishing them as patches keeps everything we wrote in one reviewable diff, and the check fetches Blanc itself from its author's repository by commit hash. Applying the patches with their recorded author and dates rebuilds commit `63a8b91ff4956cdd9b47d31520e351b7c9f67eb2` hash for hash, and `check.sh` stops if it does not.
