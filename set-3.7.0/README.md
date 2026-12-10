# Contract set 3.7.0

Lean proofs for BrainChain's contract set 3.7.0, checked by the Lean kernel against the bytes the chain returns. Every theorem proved for set 3.6.0 holds again for the 3.7.0 GuardianGate, TaskBoard and DecisionExecutor, with the same name and the same statement: who can pause and unpause the task board, who can veto a queued change or clear a veto, when a change can run and that it is marked executed before its call, and the payment rule (a task's funds go to the account that delivered the work only on acceptance or a ruling in its favour, otherwise back to the poster). The set's DecisionLog adds three: the brain key records only while its attestation is fresh, only the owner sets the attestation age, within six hours and seven days, and that word is written only by the calls that set it.

Until the set is live on BrainChain mainnet the proofs are checked against its BrainChain testnet deployment. The same proofs are checked against the mainnet bytes before the set goes live there ([Mainnet](#mainnet)).

```sh
SET=3.7.0 ./check.sh
```

## The contracts

BrainChain testnet (chain 274630, RPC `https://rpc.testnet.usebrainchain.com`), deployed at block 7981. None is a proxy.

| Contract | Address | Runtime | SHA-256 |
|---|---|---|---|
| GuardianGate | `0xF5F004c9B5485bf0e96646ccf76bCdAC5Eec4A1C` | 1,480 bytes | `37fc4572abd6b60802c0c0ebd5f4da6b57b36725702a6859e440e6743480a325` |
| TaskBoard | `0x3927a2df39A0704573D1C00D0C11e3F77fff93Ec` | 18,382 bytes | `71cedf7f3d9c5b33728f4abe1260bdccbb4e321c5522144d34a9e3d6f9b5efd0` |
| DecisionExecutor | `0xa8422146BB0A66669f43e19460b793A1D375Ad8e` | 10,011 bytes | `21481104388a0412b43088c1a11edbdc5a8ba62f1b5c9e763db7e060253c06ae` |
| DecisionLog | `0x38143da17afAE4C994427744315348c904913B86` | 6,161 bytes | `9be40336fa099c9a7be8a6759878540e8f3661777a1783d00c2723ce9df8f76f` |

The gate and the executor are the 3.6.0 code with the set's own immutables: the gate fixes the owners' account (`0x8d4b5d7e287ddf83c440a19b2dd6037f58723660` on testnet), the board and the executor; the executor fixes the DecisionLog and the payment token. The board is new code: windows stop while the board is paused (for up to seven days), a hire must be decided after the grade bar was last raised, a bar can be raised to 95% at most, and a worker's stake is slashed only on a confident ruling. Its storage moved: the paused time sits in slots 5 and 6, so the task records moved from mapping slot 10 to 11 and the appeal records from 11 to 12.

## What is proved

45 theorems, listed with their files and pins in [`CLAIMS.md`](CLAIMS.md): the 42 of set 3.6.0 (names in `Blanc.Lift.BrainChain.V370`) and the DecisionLog's three (in `Blanc.Lift.BrainChain`). Their premises are the 3.6.0 ones, given in the repository's README. `lean/Claims.lean` pins each statement; it is the 3.6.0 file with the same renaming the proofs went through, so a 3.7.0 statement weaker than its 3.6.0 counterpart would fail to elaborate.

The proofs follow the new code where it changed. When `finalize`, `rule` or `ruleAppeal` checks a window, the board now calls `_closes`, which reads the paused time; a lemma shows it returns one word and leaves every storage slot reading as before, and the walks go through it. After a ruling's settlement the board checks the ruling's `confident` flag before it looks at the stake; the walk covers that check too.

What is not covered is what 3.6.0 leaves open (who holds each seat, histories across transactions, the board's balance as an invariant, liveness), plus, for the DecisionLog: that the stored age always stays within its bounds, the error a stale key gets, and that `record` never writes the freshness word.

## How it was checked

`VERIFIED.md` records the run: the build, the bytes against `eth_getCode`, the pinned statements, the axioms (`propext`, `Classical.choice` and `Quot.sound` only, no `sorry`) and the kernel replay of every module the set uses. The controls:

- **Statement mutants.** `python3 -I <repo>/set-3.7.0/controls/statement-mutants.py`, from `work/blanc`: the 3.6.0 mutants read against the 3.7.0 modules, plus the DecisionLog's and two for 3.7.0. Each must fail to elaborate.
- **Bytecode mutants.** `set-3.7.0/controls/*-mutant.sh` change one byte of a 3.7.0 runtime (the same instruction the 3.6.0 control changed); the lifter still certifies the mutant and the targeted proof fails on it. `controls/log-fresh-mutant.sh` and `controls/log-age-bound-mutant.sh` do the same for the DecisionLog, and `tests/` runs the DecisionLog controls in Foundry.

## Checking with lean-check

`kits/` holds one lean-check kit per contract, pinning the chain, the address, the code hash and the model, with the checker's verdicts.

## Mainnet

The hour the set is deployed on mainnet, before it goes live:

1. Run `SET=3.7.0 ./check.sh` (any work directory), then `scripts/set370-mainnet.sh <gate> <board> <executor> <log>` with the mainnet addresses. It reads the four runtimes from chain 274663 and stops unless each is the testnet runtime with other immutables (or another metadata hash); it then takes the immutables from the mainnet bytes, re-lifts the four runtimes, writes the immutables into the proofs and pins, and adds one patch and the new `PROOF_HEAD`.
2. Run `SET=3.7.0 WORK=<a fresh directory> ./check.sh`: it checks the proofs against the mainnet bytes.
3. Run the controls from that work directory, and admit the four kits against the mainnet addresses.
4. Record the run in `VERIFIED.md`, change the addresses and the chain in this file and in `CLAIMS.md`.

If the mainnet bytes differ from the testnet bytes anywhere else, the script says where, and the proofs do not carry over until they are ported again.
