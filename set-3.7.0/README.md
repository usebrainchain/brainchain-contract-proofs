# Contract set 3.7.0

Lean proofs for BrainChain's contract set 3.7.0, checked by the Lean kernel against the bytes BrainChain mainnet returns for the set's GuardianGate, TaskBoard, DecisionExecutor and DecisionLog, and against the testnet bytes of its WorkerStaking. They cover who can pause the task board and move its seats, who can veto or run a governance change, how a task's funds move, and the set's new rules: a rule-graded task pays only on a pass signed by the board's verdict signer, the brain key records only while its attestation is fresh, and only the staking contract's owner decides which task boards may hold, release or slash a stake.

The check runs against the set's BrainChain mainnet deployment:

```sh
SET=3.7.0 ./check.sh
```

## The contracts

BrainChain mainnet (chain 274663, RPC `https://rpc.usebrainchain.com`), deployed on 28 December 2026 in blocks 10450 to 10466. None is a proxy. The board's verdict signer is a value in its storage that the admin sets through the timelock; the theorems speak of the stored value, so they hold for any signer the admin names.

| Contract | Address | Runtime | SHA-256 |
|---|---|---|---|
| GuardianGate | `0xeBB951BeBB601058C07447fFf843DE52518B8D46` | 1,480 bytes | `bf6ebbbb1fdc61e1d7d6fd02b0b07819006453d7ef873cec20e14f7203fe0b34` |
| TaskBoard | `0xA5645907327Fe38667e3669f232bed4f146aC49B` | 21,159 bytes | `05535ed2a213b192b58c13f9ddc2d7c58478c6d59e51311bc622094a03becb2d` |
| DecisionExecutor | `0xd23c314DFB2F3B2fd759D38c16444837940ee641` | 10,598 bytes | `8c5d1c7725b01fac9c2ddbb1524d3aeb73b5b11614156d4a5fe39a8aaf65aafb` |
| DecisionLog | `0x664C6B5fD144b3f6FAEaF3a8e61187382Dcf6193` | 6,181 bytes | `cd5c5ab567ed4c3c589f449c8d9c50f77fce4ea6eaf25470c2f0ca3eb29274d0` |

The gate fixes the owners' account (their Safe, `0xdfefbdbf680568e8dc44abbbd657c0701964cc8c`), the board and the executor; the board fixes the payment token (USDG, `0x8ebfece96c0aef7fd23425d846a302a552c8c451`), the DecisionLog, the model registry and the staking contract; the executor fixes the DecisionLog and the token. These immutables are part of the certified bytes.

The set keeps the WorkerStaking already deployed on mainnet, `0x1FD895474772081B20914839a9dD9042bCB60Ff0`, an older build, and the board's staking immutable names it. The staking theorems are about the WorkerStaking of the testnet deployment, `0xb770D0dCAF48E463e37aa04651E82b9a442EA7F1` (5,703 bytes, SHA-256 `1bab07e8b79e3480a6a8cc6afa9e2ac6e3e6e874172c110654e28d50db49e35c`). Until the mainnet contract is lifted and proved (step 2 under "Mainnet" below), `check.sh` does not compare staking bytes with mainnet.

The theorems were first checked against the set's BrainChain testnet deployment (chain 274630, blocks 10444 to 10469), whose gate, board and executor differ from the mainnet ones only in their immutables and whose DecisionLog has the same bytes; `VERIFIED.md` records those runs.

## What is proved

Every theorem below is about the deployed bytes above (for the staking theorems, those of the testnet WorkerStaking), for any caller, calldata and starting storage, under the premises the repository's README lists for set 3.6.0 (a call frame that starts at the first instruction with an empty stack and memory, on a fork the model covers). Some add premises that two storage slots computed with Keccak-256 differ, or that a call's return data is shorter than 2^200 bytes. `CLAIMS.md` gives each theorem's premises, its file and the line of `lean/Claims.lean` that pins its exact statement.

### Carried over from set 3.6.0

40 of the 42 theorems proved for set 3.6.0 hold again on these bytes with the same name and the same statement, read against the new code:

- **GuardianGate:** only the owners' account can unpause the board, the watcher can only pause, only the owners' account or the watcher can veto, only the owners' account replaces the watcher, and the gate's one storage write is that replacement (`setPaused_requires_safe_or_watcher`, `unpause_requires_safe`, `veto_requires_safe_or_watcher`, `setWatcher_requires_safe`, `storage_writes`).
- **TaskBoard seats:** only the guardian or the owner pauses the board, and only the owner replaces the guardian or the owner (`setPaused_requires_guardian_or_owner`, `setGuardian_requires_owner`, `setOwner_requires_owner`).
- **DecisionExecutor:** only the guardian vetoes a queued change, only the DecisionLog's owner clears a veto or replaces the guardian, and a change runs only if it has not run, was not vetoed, and its time lock ended no more than 14 days before (`veto_requires_guardian`, `clearVeto_requires_admin`, `setGuardian_requires_admin`, `execute_requires_open_change`).
- **The payment rule:** `finalize` refunds the poster of an open, hired or submitted task; it pays the account that delivered only when the stored grade or ruling accepts the work, and otherwise refunds the poster; `rule` and `ruleAppeal` pay exactly as the DecisionLog's record of the ruling says (`finalize_refunds_poster`, `finalize_pays_on_acceptance`, `rule_pays_on_ruling_by_log`, `ruleAppeal_pays_on_ruling_by_log`, and the 18 supporting theorems listed in `CLAIMS.md`).
- The certificate and jump checks of the gate, board and executor (`cert_check`, `jumps_ok`).

The board's settlement changed under these proofs: it now releases a worker's stake when the task records that the stake is held, where 3.6.0 asked the staking contract whether the task's model was a staked worker. The settlement makes one external call fewer, and the payment statements are unchanged. A ruling that pays now passes the verdict check first; `rule_pays_only_verified` and `ruleAppeal_pays_only_verified` (below) state what that check guarantees.

### Retired, with their replacements

Two 3.6.0 statements are false on the new bytes, because the functions they describe changed. Each is replaced by the statement that holds:

- `Board.pausedWord_writes` named `setPaused`, `setGuardian` and `post` as the only calls that can write slot 5. The new `postRuleGraded` runs the same posting code, so it must be named too: **`Board.pausedWord_writes_posts`** adds it and is otherwise the same statement.
- `Executor.execute_marks_before_call` said that the only external instruction of an `execute` frame is the change's `CALL`, made after the change is marked executed. `execute` now asks the DecisionLog whether the decision that queued the change is still the latest about its call, with a `STATICCALL` after the mark and before the `CALL`. **`Executor.execute_marks_before_calls`** says that every external instruction of an `execute` frame is that `STATICCALL` or the `CALL`, and that each runs with the change already marked executed.

### New in set 3.7.0

**The verdict path (TaskBoard).** A rule-graded task (one posted with a statement hash) pays only once the board's verdict signer has signed a pass for the delivered result.

- `proveVerdict_signed_accepting`: a successful `proveVerdict` ran on a rule-graded task, and the ECRECOVER precompile answered with the board's stored verdict signer for the EIP-712 digest of an accepting verdict: this task, its stored result hash and statement hash, `accepted` set to true, under the board's own domain (its name, version "1", the chain and the board's address). A zero signer never passes.
- `proveVerdict_signed_worker`: the same, and when the task's worker id is an account address, the worker inside the signed verdict is that account.
- `gradeWithVerdict_signed_accepting` and `gradeWithVerdict_signed_worker`: the same two statements for `gradeWithVerdict`, which proves the verdict and applies the grade in one call.
- `proveVerdict_requires_signer` and `gradeWithVerdict_requires_signer`: the shorter forms, without the digest.
- `grade_accepts_only_verified`: a successful `grade` that leaves a rule-graded task accepted found its verdict already proven. `finalize` pays the worker only on an accepted task (`finalize_pays_on_acceptance`).
- `rule_pays_only_verified` and `ruleAppeal_pays_only_verified`: when a ruling or an appeal ruling pays the worker of a rule-graded task, its verdict was proven before the call began. Each keeps the payment statement of `rule_pays_on_ruling` or `ruleAppeal_pays_on_ruling` and adds this condition.
- `setVerdictSigner_requires_admin`: a successful `setVerdictSigner` was called by the account the DecisionLog's `owner()` answered with, the timelock that also names the brain key. The brain cannot choose the key that checks it.
- `verdictSignerWord_writes`: the verdict signer's slot is written only by `setVerdictSigner`, `post` or `postRuleGraded` (posting writes a task record at a slot the analysis leaves open), or at a Keccak-256 slot a call computed as that slot.

**Daily re-attestation (DecisionLog).**

- `record_requires_fresh_attestation`: while an attestation verifier is set, a successful `record` runs at a block time no later than the brain's last attestation plus the stored maximum age, so a brain that has not re-attested within that age cannot record a decision. The verifier and the age are values in the DecisionLog's storage; the theorem holds for any of them.
- `setMaxAttestationAge_requires_owner_in_bounds`: only the DecisionLog's owner sets the maximum age, and only to a value between six hours and seven days.
- `freshWord_writes`: the word that holds the attestation time and the maximum age is written only by `setMaxAttestationAge`, `setBrain`, `attestBrain` or `record`, or at a Keccak-256 slot a call computed as that word.

**Stakes carried across sets (WorkerStaking).** One staking contract serves every task board set, so a worker's stake carries over when a new board takes over. Only boards on its slasher list can touch a stake, and only its owner keeps that list. These theorems are about the testnet WorkerStaking (see "The contracts"):

- `setSlasher_requires_owner` and `setOwner_requires_owner`: a successful `setSlasher` or `setOwner` was called by the staking contract's owner.
- `hold_requires_slasher`, `release_requires_slasher` and `slash_requires_slasher`: a successful `hold`, `release` or `slash` was called by an account on the slasher list.
- `slashers_writes`: an entry of the slasher list is written only by `setSlasher`, unless its Keccak-256 slot coincides with another slot the contract writes.
- `frame_writes`: `hold`, `release` and `slash` write only outside the slasher list: the reentrancy guard, the owner and config words, and workers' stake and held-task records.
- `cert_check` and `jumps_ok` for the DecisionLog and the WorkerStaking.

## What is not proved

What 3.6.0 leaves open stays open: who holds each seat on chain (read with `scripts/seats.sh` and `scripts/log-seats.sh`), histories across transactions, the board's balance as an invariant, and liveness. For the new rules in particular:

- That only `proveVerdict` and `gradeWithVerdict` set a task's verified flag. The theorems show that a pass is checked whenever those two calls succeed and that grading and rulings read the flag before paying; they do not exclude another call writing it.
- When a worker id is not an account address, which worker the signed verdict names. The board then asks the model registry for the worker's account, and the theorems leave that answer open.
- That the four constants of the digest (the verdict and domain type hashes, the name and the version hash) are the Keccak-256 hashes of their strings. Anyone can recompute them; the theorems use them as the bytes push them.
- That the steps chain across transactions. Each theorem is about one call frame, so "a verdict was proven, the task was graded, then `finalize` paid" is three theorems, not one.
- The DecisionLog: that the stored maximum age always stays within its bounds, the error a stale key gets, and that `record` never writes the freshness word.
- The WorkerStaking: that the contract holds every stake it records. On mainnet, set 3.7.0 keeps the WorkerStaking already deployed there, whose bytes differ from the testnet contract's; the staking theorems are not claimed for it until they are proved on its bytes (step 2 under "Mainnet").

## How it was checked

`VERIFIED.md` records the runs, the latest against mainnet on 29 December 2026: the build, the bytes against `eth_getCode`, the pinned statements, the axioms (`propext`, `Classical.choice` and `Quot.sound` only, no `sorry`) and the kernel replay of every module the set uses.

## Checking with lean-check

`kits/` holds one lean-check kit per contract, pinning the chain, the address, the code hash and the model. The gate, board, executor and log kits name the mainnet contracts at block 10466; the staking kit names the testnet contract. The gate, board, executor and log verdicts in `kits/*/verdicts.json` are those of the mainnet kits, admitted on 29 and 30 December 2026; the staking kit's are those of the testnet kit, admitted on 21 December 2026.

## Mainnet

The set was deployed on mainnet on 28 December 2026. The steps that move the proofs to it:

1. Done on 29 December 2026. Run `SET=3.7.0 ./check.sh` (any work directory), then `scripts/set370-mainnet.sh <gate> <board> <executor> <log>` with the mainnet addresses. It reads the four runtimes from chain 274663 and stops unless each is the testnet runtime with other immutables (or another metadata hash); it then takes the immutables from the mainnet bytes, re-lifts the four runtimes, writes the immutables into the proofs and pins, and adds one patch and the new `PROOF_HEAD`. On the mainnet bytes it found no other difference and added patch 0028 and `PROOF_HEAD` `679d623`.
2. Open. Lift the mainnet WorkerStaking the set keeps (`0x1FD895474772081B20914839a9dD9042bCB60Ff0`) and prove the staking theorems on its bytes.
3. Done on 29 December 2026. Run `SET=3.7.0 WORK=<a fresh directory> ./check.sh`: it checks the proofs against the mainnet bytes.
4. Done on 30 December 2026. The gate, board, executor and log kits name chain 274663 at block 10466 and are admitted to BrainChain's checker; the staking kit waits for step 2.
5. Done. Record the run in `VERIFIED.md`, change the addresses and the chain in this file and in `CLAIMS.md`.
