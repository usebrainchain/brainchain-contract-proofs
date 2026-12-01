# Claims and where they are stated

Paths are in the patched Blanc tree at commit `89ba95d` (`work/blanc` after `./check.sh`), under `Blanc/Lift/BrainChain/`. The last column is the line in `lean/Claims.lean` where the exact statement is pinned. Names are in `Blanc.Lift.BrainChain`. The premises every theorem carries are listed in the README.

## GuardianGate (`Gate`)

| Claim | Lean name | Statement | Pin |
|---|---|---|---|
| A successful `setPaused(bool,string)` was called by the Safe, or by the watcher with a nonzero `paused` word | `Gate.setPaused_requires_safe_or_watcher` | `Gate/Guards.lean:450` | 41 |
| A successful `setPaused(false, …)` was called by the Safe | `Gate.unpause_requires_safe` | `Gate/Guards.lean:468` | 51 |
| A successful `veto(uint256,string)` was called by the Safe or the watcher | `Gate.veto_requires_safe_or_watcher` | `Gate/Guards.lean:483` | 61 |
| A successful `setWatcher(address)` was called by the Safe | `Gate.setWatcher_requires_safe` | `Gate/Guards.lean:499` | 70 |
| Every `SSTORE` a gate frame executes writes slot 0, in a `setWatcher` call by the Safe | `Gate.storage_writes` | `Gate/Writes.lean:33` | 79 |
| The certificate checks against the 1,480 deployed bytes | `Gate.cert_check` | `Gate/Check.lean:87` | 35 |
| Its jump destinations check against the deployed bytes | `Gate.jumps_ok` | `Gate/Jumps.lean:10` | 38 |

## TaskBoard (`Board`)

| Claim | Lean name | Statement | Pin |
|---|---|---|---|
| A successful `setPaused(bool)` was called by the guardian or the owner | `Board.setPaused_requires_guardian_or_owner` | `Board/Guards.lean:360` | 131 |
| A successful `setGuardian(address)` was called by the owner | `Board.setGuardian_requires_owner` | `Board/Guards.lean:376` | 140 |
| A successful `setOwner(address)` was called by the owner | `Board.setOwner_requires_owner` | `Board/Guards.lean:392` | 149 |
| Every `SSTORE` to slot 5 a board frame executes is in `setPaused`, `setGuardian` or `post`, or at a Keccak-addressed slot the call computed as 5 | `Board.pausedWord_writes` | `Board/Writes.lean:90` | 158 |
| The certificate checks against the 17,313 deployed bytes | `Board.cert_check` | `Board/Check.lean:41` | 125 |
| Its jump destinations check against the deployed bytes | `Board.jumps_ok` | `Board/Jumps.lean:10` | 128 |

## Definitions the statements unfold to

| Name | Meaning | Definition | Pin |
|---|---|---|---|
| `Gate.code`, `Board.code` | the certified bytes | `Gate/Cert.lean:11`, `Board/Cert.lean:1109` | |
| `Gate.safe` | `0xdfefbdbf680568e8dc44abbbd657c0701964cc8c`, the gate's immutable `safe` | `Gate/Guards.lean:34` | 19 |
| `Gate.watcherIn` | the address in slot 0 of the frame's own storage | `Gate/Guards.lean:37` | 22 |
| `Gate.setPausedSelector`, `vetoSelector`, `setWatcherSelector` | `0x5b95e0a6`, `0xb9180682`, `0x24f48bc5` | `Gate/Guards.lean:40`, `:43`, `:46` | 26, 29, 32 |
| `Board.ownerIn` | the address in slot 4 of the frame's own storage | `Board/Guards.lean:25` | 94 |
| `Board.guardianIn` | the low 20 bytes of slot 5 of the frame's own storage | `Board/Guards.lean:28` | 98 |
| `Board.setPausedSelector`, `setGuardianSelector`, `setOwnerSelector`, `postSelector` | `0x16c38b3c`, `0x8a0dac4a`, `0x13af4035`, `0xff6a51ce` | `Board/Guards.lean:31`, `:34`, `:37`, `Board/Writes.lean:26` | 102, 105, 108, 111 |
| `Board.HashSlot` | a slot term of hash shape among the board's root write sites, evaluated on the frame's caller, address and calldata | `Board/Writes.lean:82` | 114 |
| `Board.hashShaped` | `keccak256(key ‖ base)`, possibly plus a constant, with every part known | `Board/Writes.lean:37` | 119 |
| `Sevm.argWord`, `Sevm.selector` | calldata word `4 + 32k`; the first four calldata bytes | Blanc, `Blanc/CommonCore.lean:233`, `:222` | |
| `Exec.Deriv.successfulSstore?` | an `SSTORE` step of a frame, with its key and value | Blanc, `Blanc/ExecutionOccurrence.lean:413` | |
| `CoveredFork` | Prague, Osaka, BPO1 or BPO2 | Blanc, `Blanc/Semantics.lean:167` | |
