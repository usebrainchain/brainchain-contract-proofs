# BrainChain contract proofs

Lean proofs, checked by the Lean kernel against the bytes deployed on BrainChain mainnet, of who controls BrainChain's task board and its decision executor. Through the GuardianGate, BrainChain's owners can pause and unpause the board, the watcher can only pause, and only the owners can replace the watcher. On the board itself, only its guardian or its owner can change the paused flag, and only the owner can replace either of them. At the decision executor, only the guardian can veto a queued change, only the admin can clear a veto or replace the guardian, a change runs only while it is neither executed nor vetoed and only between its time lock's end and 14 days after, and it is marked executed before it makes its call. On the task board, a task's bounty is paid out, less the fee, only when its stored grade or ruling accepted the work, and otherwise it can only go back to the poster; a ruling or an appeal ruling settles the task only as the DecisionLog's record says. Each theorem with premises is checked together with a run of the deployed code in which its case happens.

The proofs are built on [Blanc](https://github.com/skbaek/blanc) by skbaek, which lifts deployed EVM bytecode into Lean and proves theorems about it, and on Blanc's EVM semantics, [Jaune](https://github.com/skbaek/jaune). Blanc is MIT licensed; its license is in `LICENSE-BLANC`. This repository holds our patches on top of Blanc commit `bdb2984`, a script that rebuilds and checks them from scratch, the statements as contract property kits for BrainChain's public checker, [lean-check](https://github.com/usebrainchain/lean-check), and the controls run alongside them.

```sh
./check.sh
```

## Contract set 3.7.0

BrainChain moved to contract set 3.7.0 on 30 December 2026. Its proofs are in [`set-3.7.0/`](set-3.7.0/README.md): 173 theorems, checked by the Lean kernel against the bytes BrainChain mainnet returns for the set's GuardianGate, TaskBoard, DecisionExecutor and DecisionLog. 40 of the 42 theorems below hold again, with the same statement, for the set's gate, board and executor; the other two describe functions that changed and are restated. New theorems cover the board's verdict path, the DecisionLog's daily re-attestation and the WorkerStaking contract that carries stakes from one set to the next; the staking theorems are still about the testnet WorkerStaking, and the mainnet one is next. `SET=3.7.0 ./check.sh` runs them; the claims and the recorded runs are in `set-3.7.0/CLAIMS.md` and `set-3.7.0/VERIFIED.md`. This page and the files at the top level are about set 3.6.0, which BrainChain ran until then.

## The contracts

All three contracts belong to BrainChain release 3.6.0 on BrainChain mainnet (chain 274663, RPC `https://rpc.usebrainchain.com`), the set BrainChain ran until 30 December 2026. None is a proxy.

| Contract | Address | Runtime | SHA-256 |
|---|---|---|---|
| GuardianGate | `0x3e5e23a5fF6548958ab3dDf42c51A59713cE550C` | 1,480 bytes | `3afb4a48cdac97d7ab4d728c09f1c20c107279c7e73c523db29b98dec9d7aac1` |
| TaskBoard | `0xf72857aABB25Fe1393b57d2356A090A7000ED13e` | 17,313 bytes | `f6b5c6254c9462c1f08fba8cc04eabcdb742d84eea66709d56d14fefc321b7ea` |
| DecisionExecutor | `0x0eDd6c7dC362BC8ee4601A09d72eB7c651FcD88f` | 10,011 bytes | `1eaf452b420dabde6aef8e313153336b61e1ba9126ece3e8473547c0885ba06f` |

The gate sits in the guardian seat of the task board and of the decision executor. Its bytes fix the owners' account as the immutable `safe`; storage slot 0 holds the watcher, an agent with its own key. The task board keeps its owner in slot 4 and packs its guardian and its `paused` flag into slot 5. While the board is paused, no new task can be posted and no decision of the brain is applied; delivery, disputes and settlement keep working.

The decision executor owns the board. It runs a change (a call to itself, the board or the model registry) only after the brain has adopted it in a recorded decision, the change has been queued and its time lock has passed; the guardian can veto it in the meantime. The executor keeps its guardian in slot 3 and fixes in its bytes the DecisionLog `0x53e0137e45C8bAc1018802aD36060cDda3B159F0`, whose `owner()` is the executor's admin. A queued change's record sits at `keccak256(id ‖ 7)`; its third word packs `eta`, the time the change may first run (low 8 bytes), and the flags `executed` (byte 8) and `vetoed` (byte 9).

Blanc's lifter turns each runtime into a certificate (23 entries for the gate, 248 for the board, 153 for the executor), which the kernel checks against the bytes (`cert_check`, `jumps_ok`). Every theorem is stated over Jaune's execution of the bytes themselves. The Solidity source plays no part in the proofs; `scripts/rebuild.sh` shows that [usebrainchain/brainchain](https://github.com/usebrainchain/brainchain) at tag `v3.6.0`, built with solc 0.8.24, gives the same bytes once the immutables are filled in, up to the metadata hash.

Who holds each seat is a matter of storage, which the theorems leave open. `scripts/seats.sh` reads it. At block 6301 the board's guardian is the gate, the board's owner is the decision executor, the executor's guardian is the gate, the watcher is `0xc29d469ad0b802b8cf65e1c38fccf1428bcbab13`, and the executor's admin is the admin timelock `0xB23F49390061B1E7Faf0F99B146E491Ee1574B1e`, on which the owners propose with a 48-hour minimum delay. The executor's own time lock is 48 hours.

## Premises

Every theorem except the two storage-write theorems is about one execution frame `F` running a contract's certified code, and assumes:

1. `F` starts at pc 0 of the certified bytes (`F.sevm.code = code`) with an empty stack and empty memory. Every fresh call frame starts this way.
2. The first four bytes of calldata are the entry point's selector. The rest of the calldata is unconstrained.
3. The fork is one Blanc covers: Prague, Osaka, BPO1 or BPO2.

The theorems in the first table below also assume that the frame finishes normally (`F.exn = .ok post`); a frame that ends in `REVERT` or an exceptional halt has no such result. The theorems about every external instruction or every `CALL` a frame executes hold whether or not the frame later succeeds.

The payment theorems that can reach a payout (all but `finalize_refunds_poster` and the two status 6 and 7 theorems) also assume that every reply the frame received from its own earlier `CALL`s and `STATICCALL`s is shorter than 2^200 bytes. The EVM's gas rule guarantees this for any real run; the model does not track it. The bound covers only the replies the frame itself received: the same bound taken over every possible run of a call would be false, as `runFree_replies_refuted` shows.

The storage-write theorems are about every `SSTORE` step on the same-frame chain of a frame that starts at pc 0 of the certified bytes, on a covered fork, whether or not that frame later reverts.

`execute_requires_open_change` has one more premise: the change record's third word is not slot 0. The executor reads it after its reentrancy guard has written slot 0, and only a Keccak-256 output of `2^256 - 2` would make the two the same. The board's `finalize` theorems have the same premise for the task record's second word, and, where a ruled or appealed task is covered, for the appeal record.

Nothing is assumed about the caller, the call value, the contract's storage or the rest of the world.

## Theorems

"The watcher", "the guardian" and "the owner" are the addresses in the storage the frame starts with: slot 0 of the gate, the low 20 bytes of slot 5 and slot 4 of the board. "The owners' account" is the gate's immutable `safe`. All names are in the namespace `Blanc.Lift.BrainChain`. `CLAIMS.md` gives the file and line of each statement.

| Contract | Lean name | Entry point | If a run of the entry point succeeds, then |
|---|---|---|---|
| gate | `Gate.setPaused_requires_safe_or_watcher` | `setPaused(bool,string)` | the caller is the owners' account, or the `paused` argument is nonzero and the caller is the watcher |
| gate | `Gate.unpause_requires_safe` | `setPaused(bool,string)` with `paused` zero | the caller is the owners' account |
| gate | `Gate.veto_requires_safe_or_watcher` | `veto(uint256,string)` | the caller is the owners' account or the watcher |
| gate | `Gate.setWatcher_requires_safe` | `setWatcher(address)` | the caller is the owners' account |
| board | `Board.setPaused_requires_guardian_or_owner` | `setPaused(bool)` | the caller is the guardian or the owner |
| board | `Board.setGuardian_requires_owner` | `setGuardian(address)` | the caller is the owner |
| board | `Board.setOwner_requires_owner` | `setOwner(address)` | the caller is the owner |
| executor | `Executor.veto_requires_guardian` | `veto(uint256)` | the caller is the guardian |
| executor | `Executor.clearVeto_requires_admin` | `clearVeto(address,bytes4)` | a static call to the DecisionLog asking `owner()`, over the starting state, succeeds with at least 32 bytes whose first word is the caller's address |
| executor | `Executor.setGuardian_requires_admin` | `setGuardian(address)` | the same `owner()` answer |
| executor | `Executor.execute_requires_open_change` | `execute(id)` | in the starting storage, change `id`'s `executed` and `vetoed` flags are 0, and the block time is at least its `eta` and at most `eta + 1,209,600` seconds (14 days) |

| Contract | Lean name | For every external instruction a frame running the entry point executes, whether or not the frame later succeeds |
|---|---|---|
| executor | `Executor.execute_marks_before_call` | in `execute(id)`, it is a `CALL`, and the storage it runs over holds change `id`'s record word with `executed` set to 1 and every other byte as the frame found it (`markExecuted`) |
| board | `Board.finalize_never_calls_status6`, `Board.finalize_never_calls_status7` | in `finalize(id)` on a task stored as paid or refunded, there is none: no `CALL`, `STATICCALL` or other call |

| Contract | Lean name | For every `SSTORE` a frame running the bytes executes |
|---|---|---|
| gate | `Gate.storage_writes` | it writes slot 0, the frame's selector is `setWatcher(address)` and its caller is the owners' account |
| board | `Board.pausedWord_writes` | if it writes slot 5, the frame's selector is `setPaused(bool)`, `setGuardian(address)` or `post(uint128,uint64,bytes32,string)`, or the slot is one the call computed with Keccak-256 from its own calldata and it came out as 5 |
| all three | `cert_check`, `jumps_ok` in each namespace | the certificate, its jump destinations included, checks against the deployed bytes |

The payment theorems are about every `CALL` a frame executes, whether or not the frame later succeeds. `CLAIMS.md` states each one in full, with every premise.

| Contract | Lean name | For every `CALL` a frame running the entry point executes |
|---|---|---|
| board | `Board.finalize_refunds_poster` | in `finalize(id)` on a task stored as open, hired or submitted, it is the staking release or the transfer of the task's funds back to the poster |
| board | `Board.finalize_pays_on_acceptance` | in `finalize(id)` on a task in any status, it is the staking release, the refund to the poster, the fee and the payee's transfer, or for an appealed task the appeal bond's transfer to the appellant; the fee and payee transfers happen only when the stored acceptance or ruling flag is set, and a paid or refunded task makes no call |
| board | `Board.rule_pays_on_ruling_by_log` | in `rule(id, decisionId)`, it is the staking release, the refund to the poster, or the fee and payee transfers, for a flag computed from the record the DecisionLog returned, after the board checked that the caller is the brain the DecisionLog names |
| board | `Board.ruleAppeal_pays_on_ruling_by_log` | in `ruleAppeal(id, decisionId)`, it is the appeal bond's transfer or a settlement whose flag is computed from the DecisionLog's second record |

`Board.finalize_pays_graded`, `finalize_pays_disputed`, `finalize_pays_ruled` and `finalize_pays_appealed` state the settlement rule for one status each, and `Board.rule_pays_on_ruling` and `Board.ruleAppeal_pays_on_ruling` state the ruling rule with the flag as the board read it.

The `paused` argument, and the change `id`, is the calldata word at offset 4, as the ABI decoder reads it; for `paused` the decoder also requires it to be 0 or 1. The `owner()` conclusions have the form of the stock token proofs' role conclusions: they fix what the DecisionLog answers over the frame's starting state and say nothing about its code.

Read together: through the gate, a pause needs the owners' account or the watcher and an unpause needs the owners' account; the gate writes nothing but the watcher, and only for the owners' account. On the board, the paused flag changes only in `setPaused`, called by the guardian or the owner, or in `setGuardian`, called by the owner (which rewrites the guardian bytes of the same slot). `post` stays in the list because it writes the new task's record at slots computed from the task counter in storage, which the write-site certificate does not resolve; in the source those slots are fields of a mapping entry, addressed by Keccak-256 like the last case.

## What is not covered

- **Who holds the seats.** The theorems say which seat a call needs. Which address sits in each seat is storage, read by `scripts/seats.sh`, and can change through the entry points the theorems cover.
- **That a change runs at most once, across history.** `execute_requires_open_change` says a change runs only while its `executed` flag is clear, and `execute_marks_before_call` that the run sets it before its call, so the call runs over storage in which a second `execute` of the same change cannot succeed. Two steps are not Lean theorems: that `executedOf (markExecuted w) = 1` for every word `w` (both are defined byte by byte; the step is a word fact about division and masks that the libraries here do not supply), and the history invariant that nothing clears the flag afterwards (`queue` writes only fresh records, under a counter). The same holds for a veto: the change's own `vetoed` flag is checked; that `veto` sets it and nothing clears it is not proved.
- **The veto by function.** `execute` also refuses a change whose function on its target a veto has shut (`vetoed[target][selector]`). That lookup runs on every path both execute theorems follow, but neither states anything about it: the selector is read from the stored calldata (short or long `bytes` encoding) by a routine (entry 65) the walks cross without following, so the slot looked up is not tied to the change's data.
- **The DecisionLog and the timelock.** The admin conclusions fix what the DecisionLog's `owner()` answers, whatever its code. That its owner is the admin timelock, and that the owners propose there with a 48-hour delay, are readings by `scripts/seats.sh`.
- **Payments, the remaining parts.** The payment theorems do not tie the DecisionLog record's subject word to the task, do not name the appeal bond's recipient in `ruleAppeal`, and say nothing about storage across transactions, so the balance of the board as an invariant over its history is not proved. See [Payments](#payments).
- **What the runs show.** The runs checked with each theorem execute the deployed bytes in worlds built for the purpose: the payment token answers `true`, the staking contract answers with zero bytes and the DecisionLog is a short stub with fixed answers. They show that each theorem's premises can all hold and that its case can happen on these bytes, not that it happened on chain.
- **What the call does after its check.** No theorem says what a successful call writes, apart from the two storage-write theorems, or that the gate passes the same `paused` value on to the board.
- **Liveness.** No theorem says an authorised call always succeeds; the runs checked with the guard theorems show one succeeding in a world built for it. `tests/` runs the deployed gate bytes in Foundry: the owners' account can unpause; a stranger and the watcher cannot.
- **Other frames.** Each theorem is about one frame. A write to the board's storage from a frame that runs other code, which only a `DELEGATECALL` or `CALLCODE` from the board itself could create, is not covered; the board's certificate contains neither instruction.
- **The chain.** BrainChain is an Arbitrum Orbit chain. Reading the theorems as statements about it assumes it executes these opcodes as the modelled Ethereum forks do.

## Payments

The task board pays a task's funds to its payee only when the task was accepted or a ruling went its way, and otherwise refunds the poster. That rule is proved per entry point: `Board.finalize_pays_on_acceptance` for settlement in every stored status, and `Board.rule_pays_on_ruling_by_log` and `Board.ruleAppeal_pays_on_ruling_by_log` for the payouts a ruling or an appeal ruling sets off, with the flag computed from what the DecisionLog returned. A task stored as paid or refunded makes no call of any kind in `finalize` (`Board.finalize_never_calls_status6`, `Board.finalize_never_calls_status7`).

The statements rest on `ReachKit.lean`, which walks a frame's prefix to any external instruction it executes, and on lemmas for the safe-transfer helper (`safeTransfer_call`, `safeTransfer_returned`), the settlement arms (`settle_refund`, `settle_pay`), the appeal bond's payout (`bond114_call`, `bond114_gen_call`, `bond114_gen_returned`) and the DecisionLog reads (`req148_inside`, `req148_returned`, `req148F_returned`). The lemmas are stated for any step relation and bound the replies of the steps they are given; the `finalize`, `rule` and `ruleAppeal` theorems give them only the frame's own steps. Their premises are listed in `CLAIMS.md`.

Not proved: that the record the DecisionLog returns names this task as its subject, the appeal bond's recipient in `ruleAppeal`, and the board's balance as an invariant across transactions, which needs a history argument over every entry point.

## How it was checked

- **No `sorry` and no new axioms.** `check.sh` prints `#print axioms` for each of the 111 entries in `lean/Axioms.lean` (the 42 theorems in `CLAIMS.md`, the 66 runs checked with them, `runFree_replies_refuted` and two weaker forms of the status 6 and 7 theorems), fails on any axiom beyond `propext`, `Classical.choice` and `Quot.sound`, and scans every module the patches add for `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `axiom`, `opaque` and `unsafe`.
- **Kernel replay.** Every module the patches add is replayed declaration by declaration with `leanchecker`.
- **A run for each theorem.** For every theorem with premises, `lean/Claims.lean` also pins two runs of the deployed bytes, each walked step by step by the kernel (`decide +kernel` or kernel `rfl`) and replayed with `leanchecker`: one in which all of the theorem's premises hold at once, and one in which they hold in the case the theorem is about, such as a finalize or a ruling that pays, a guarded call that succeeds or a write that happens. The run enters the contract's code from a world that holds the contracts it calls, and every step is Jaune's.
- **Exact statements.** `lean/Claims.lean` restates every theorem and every definition its statement unfolds to, and `check.sh` elaborates it against the fresh build, so a weakened statement fails.
- **The bytes are the chain's.** `check.sh` prints the certified bytes from Lean, hashes them and compares them with `eth_getCode` on chain 274663.
- **Statement mutants.** One hundred copies of the proof modules (S1 to S100), each with one change to what a theorem states and the original proofs, were elaborated: the owners' or the DecisionLog's address moved by one, a seat read from the wrong slot, a selector swapped, a seat dropped from a conclusion or swapped for another, the change record read from the wrong mapping or the wrong byte, the grace period shortened by a second, the executed mark moved to another byte, a payee, a refund recipient or a ruling flag replaced, among others. Every copy was rejected (`controls/statement-mutants.py`); five of them (S27, S32, S79, S82, S83) by the elaborator's step budget rather than a type error. Fourteen bytecode mutants in `controls/` each change one byte of a deployed contract; the lifter still certifies the changed bytes and the proof it targets fails on them.
- **A bytecode mutant of the executor.** A copy of the executor's bytes with one byte changed, so that `execute` writes the record with `executed` left at 0, still yields a checked certificate and `execute_requires_open_change` still holds on it; the proof of `execute_marks_before_call` fails on it (`controls/execute-mark-mutant.sh`).
- **A bytecode mutant of the gate.** A copy of the gate's bytes with one opcode changed, so that `setPaused` lets any caller through, still yields a checked certificate, and the proof of `setPaused_requires_safe_or_watcher` fails on it (`controls/gate-unpause-mutant.sh`). A Foundry run shows the statement is false for those bytes: a stranger can unpause (`tests/`).
- **BrainChain's checker.** Each theorem was also submitted to lean-check as a contract property task against a kit that pins the chain, the address and the code hash; the verdicts are in `kits/`.

## Running the check

`./check.sh` needs a Linux machine with git, curl and one of perl, xxd or python3. It installs elan if `elan` is not on the path, fetches Blanc at `bdb2984` from its author's repository, applies `lean/patches`, confirms the result is commit `679d623`, fetches the Mathlib cache, builds the BrainChain modules and runs the checks above. The only calls to BrainChain are reads: `eth_chainId` and `eth_getCode` on `https://rpc.usebrainchain.com` (set `RPC_URL` to use another node).

`VERIFIED.md` records a run: 6 min 44 s on 8 vCPUs replaying four modules at a time, with the toolchain, the Mathlib cache and the built modules already on the machine; building the modules from scratch took another 10 min. `SKIP_REPLAY=1` skips the kernel replay. `REPLAY_JOBS` sets how many modules are replayed at once (default 4). A second run reuses `work/`.

`controls/` holds the statement mutants and the bytecode mutants; run them from `work/blanc` after a check. `tests/` holds the Foundry run of the deployed gate bytes and the mutant (`forge test` in `tests/`). `scripts/rebuild.sh` rebuilds the contracts from source and compares them with `onchain/`; `scripts/seats.sh` reads the seats.

## Checking with lean-check

`kits/gate`, `kits/board` and `kits/executor` are contract property kits in [lean-check](https://github.com/usebrainchain/lean-check)'s format 2. Each pins the chain, the contract's address and code hash, the Lean model (Blanc `bdb2984` plus `lean/patches`; the gate and board kits pin the first three patches, the executor kit all six) and `Challenge.lean`, the statements a proof can target. With lean-check v0.2.0 checked out beside this repository:

```sh
host/admit-kit.sh ../brainchain-contract-proofs/kits/gate/kit.json ../brainchain-contract-proofs/kits/gate gate-kit
RPC_URL=https://rpc.usebrainchain.com host/run-kit-check.sh gate-kit \
  BrainChainKit.Gate.unpause_requires_safe ../brainchain-contract-proofs/kits/gate/solutions/unpause_requires_safe.lean
```

`kits/board-payments`, `kits/board-acceptance`, `kits/board-ruling` and `kits/board-ruling-log` hold the payment theorems in the same format. `kits/*/verdicts.json` records the checker's answer for every theorem.

## Layout

| Path | Contents |
|---|---|
| `check.sh` | the one-command check |
| `lean/patches/` | twenty-eight commits on top of Blanc `bdb2984` (0001 to 0019, 0024 and 0026 for set 3.6.0; 0020 to 0023, 0025, 0027 and 0028 for set 3.7.0), as `git format-patch` output |
| `lean/Claims.lean` | the exact statements, pinned |
| `lean/Axioms.lean` | `#print axioms` for every headline theorem |
| `lean/CodeHex.lean` | prints the certified bytes |
| `onchain/` | the deployed runtimes |
| `kits/` | the lean-check kits, their solutions and verdicts |
| `controls/` | statement mutants and the bytecode mutants |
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

The Lean work is twenty-eight commits on top of Blanc. Publishing them as patches keeps everything we wrote in one reviewable diff, and the check fetches Blanc itself from its author's repository by commit hash. Applying the patches with their recorded author and dates rebuilds commit `679d6235b2cd354f2fa5a0433c3aa8b486cb636a` hash for hash, and `check.sh` stops if it does not.
