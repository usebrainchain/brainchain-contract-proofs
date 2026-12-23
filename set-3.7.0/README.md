# Contract set 3.7.0

Lean proofs for BrainChain's contract set 3.7.0, checked by the Lean kernel against the bytes the chain returns for the set's five contracts: the GuardianGate, TaskBoard, DecisionExecutor, DecisionLog and WorkerStaking. They cover who can pause the task board and move its seats, who can veto or run a governance change, how a task's funds move, and the set's new rules: a rule-graded task pays only on a pass signed by the board's verdict signer, the brain key records only while its attestation is fresh, and only the staking contract's owner decides which task boards may hold, release or slash a stake.

Until the set is live on BrainChain mainnet the proofs are checked against its BrainChain testnet deployment.

```sh
SET=3.7.0 ./check.sh
```

## The contracts

BrainChain testnet (chain 274630, RPC `https://rpc.testnet.usebrainchain.com`), deployed in blocks 10444 to 10469. None is a proxy. The board's verdict signer is `0xf4Dce863d7E45F14b554d4C393F04a8b02793f6A`, a value in its storage that the admin sets; the theorems speak of the stored value, so they hold for any signer the admin names.

| Contract | Address | Runtime | SHA-256 |
|---|---|---|---|
| GuardianGate | `0xf7A83eCF7DD352aB0ED7382d7355A1BEaA03a5d8` | 1,480 bytes | `4866f234b628eb9ba3f575a6978ec2848e4fd26e9de6a6588baba37fb4b85f7e` |
| TaskBoard | `0xD20f72a752FbDb136111e5c443e0ED4F94471b49` | 21,159 bytes | `8bb2c9513e5cabea4c6691cf673e282a8c36ebc9bf519bc7cd937238d592c92a` |
| DecisionExecutor | `0xfb8EEb3659083c65F465bc0b374135Fe84f39CB0` | 10,598 bytes | `6de484c39cc490472f42ebb0c4c7997cd3b83562614fda0a21507cb6b29c21e1` |
| DecisionLog | `0xe6AF592Bd28eF095E5bA16af09EFA03f7c5deE05` | 6,181 bytes | `cd5c5ab567ed4c3c589f449c8d9c50f77fce4ea6eaf25470c2f0ca3eb29274d0` |
| WorkerStaking | `0xb770D0dCAF48E463e37aa04651E82b9a442EA7F1` | 5,703 bytes | `1bab07e8b79e3480a6a8cc6afa9e2ac6e3e6e874172c110654e28d50db49e35c` |

The gate fixes the owners' account (`0x8d4b5d7e287ddf83c440a19b2dd6037f58723660`), the board and the executor; the board fixes the payment token, the DecisionLog, the model registry and the staking contract; the executor fixes the DecisionLog and the token; the staking contract fixes $BRAIN. These immutables are part of the certified bytes.

## What is proved

Every theorem below is about the bytes in the table, for any caller, calldata and starting storage, under the premises the repository's README lists for set 3.6.0 (a call frame that starts at the first instruction with an empty stack and memory, on a fork the model covers). Some add premises that two storage slots computed with Keccak-256 differ, or that the replies the frame itself receives are shorter than 2^200 bytes. `Board/Premises.lean` shows each of these premises can hold. `CLAIMS.md` gives each theorem's premises, its file and the line of `lean/Claims.lean` that pins its exact statement.

Until 23 December 2026, seventeen of these theorems (the nine payment theorems carried over from set 3.6.0, `rule_pays_only_verified`, `ruleAppeal_pays_only_verified` and the six verdict theorems) took a reply premise that bounded every reply the model allows from any machine state. `Board.runFree_replies_refuted` proves that premise false for every frame that can still make a call, so those statements said nothing about such frames. They now bound only the replies the frame itself receives, read the words they name from nodes of the frame's own run, and the verdict theorems name the frame's own `STATICCALL` to address 1 where they named an answer from an arbitrary world.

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

- `proveVerdict_signed_accepting`: a successful `proveVerdict` ran on a rule-graded task, and the frame's own `STATICCALL` to address 1, the ECRECOVER precompile, was answered with the board's stored verdict signer for the EIP-712 digest of an accepting verdict: this task, its stored result hash and statement hash, `accepted` set to true, under the board's own domain (its name, version "1", the chain and the board's address). A zero signer never passes. The answer is the one address 1 gives from the world at that node of the frame's run; when address 1 carries no EIP-7702 delegation there, it is the precompile's output (`reply_ecrecover`).
- `proveVerdict_signed_worker`: the same, and when the task's worker id is an account address, the worker inside the signed verdict is that account.
- `gradeWithVerdict_signed_accepting` and `gradeWithVerdict_signed_worker`: the same two statements for `gradeWithVerdict`, which proves the verdict and applies the grade in one call.
- `proveVerdict_requires_signer` and `gradeWithVerdict_requires_signer`: the shorter forms, without the digest.
- `grade_accepts_only_verified`: a successful `grade` that leaves a rule-graded task accepted found its verdict already proven. `finalize` pays the worker only on an accepted task (`finalize_pays_on_acceptance`).
- `rule_pays_only_verified` and `ruleAppeal_pays_only_verified`: when a ruling or an appeal ruling pays the worker of a rule-graded task, its verdict was proven before the call began. Each keeps the payment statement of `rule_pays_on_ruling` or `ruleAppeal_pays_on_ruling` and adds this condition.
- `setVerdictSigner_requires_admin`: a successful `setVerdictSigner` was called by the account the DecisionLog's `owner()` answered with, the timelock that also names the brain key. The brain cannot choose the key that checks it.
- `verdictSignerWord_writes`: the verdict signer's slot is written only by `setVerdictSigner`, `post` or `postRuleGraded` (posting writes a task record at a slot the analysis leaves open), or at a Keccak-256 slot a call computed as that slot.

**Daily re-attestation (DecisionLog).**

- `record_requires_fresh_attestation`: while an attestation verifier is set, a successful `record` runs at a block time no later than the brain's last attestation plus the stored maximum age. On this deployment the verifier is set and the age is 90,000 seconds (25 hours), so a brain that has not re-attested within 25 hours cannot record a decision.
- `setMaxAttestationAge_requires_owner_in_bounds`: only the DecisionLog's owner sets the maximum age, and only to a value between six hours and seven days.
- `freshWord_writes`: the word that holds the attestation time and the maximum age is written only by `setMaxAttestationAge`, `setBrain`, `attestBrain` or `record`, or at a Keccak-256 slot a call computed as that word.

**Stakes carried across sets (WorkerStaking).** One staking contract serves every task board set, so a worker's stake carries over when a new board takes over. Only boards on its slasher list can touch a stake, and only its owner keeps that list:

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
- The WorkerStaking: that the contract holds every stake it records. On mainnet, set 3.7.0 keeps the WorkerStaking already deployed there, whose bytes differ from this one; the staking theorems are about the testnet contract and are proved again on the mainnet bytes before they are claimed there.

## How it was checked

`VERIFIED.md` records the run: the build, the bytes against `eth_getCode`, the pinned statements, the axioms (`propext`, `Classical.choice` and `Quot.sound` only, no `sorry`) and the kernel replay of every module the set uses.

## Checking with lean-check

`kits/` holds one lean-check kit per contract, pinning the chain, the address, the code hash and the model, with the checker's verdicts in `kits/*/verdicts.json`.

## Mainnet

The hour the set is deployed on mainnet, before it goes live:

1. Run `SET=3.7.0 ./check.sh` (any work directory), then `scripts/set370-mainnet.sh <gate> <board> <executor> <log>` with the mainnet addresses. It reads the four runtimes from chain 274663 and stops unless each is the testnet runtime with other immutables (or another metadata hash); it then takes the immutables from the mainnet bytes, re-lifts the four runtimes, writes the immutables into the proofs and pins, and adds one patch and the new `PROOF_HEAD`.
2. Lift the mainnet WorkerStaking the set keeps and prove the staking theorems on its bytes.
3. Run `SET=3.7.0 WORK=<a fresh directory> ./check.sh`: it checks the proofs against the mainnet bytes.
4. Admit the kits against the mainnet addresses.
5. Record the run in `VERIFIED.md`, change the addresses and the chain in this file and in `CLAIMS.md`.

If the mainnet bytes differ from the testnet bytes anywhere else, the script says where, and the proofs do not carry over until they are ported again.
