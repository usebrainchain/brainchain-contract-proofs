# Contract set 3.7.0: a recorded run

`SET=3.7.0 ./check.sh`, the controls and BrainChain's checker, run on 10 December 2026 on an x86-64 Linux machine (Ubuntu 24.04, 8 vCPUs, 30 GB of memory) against the set's BrainChain testnet deployment (chain 274630), at block 9997 and after. Home paths are shortened to `~`.

## check.sh

`SET=3.7.0 ./check.sh` passed at commit `7eba75b` of this repository in 6 min 32 s, in a new `WORK` directory: Blanc fetched from its author's repository, the twenty-four patches applied (a first attempt minutes earlier fetched and patched the sources, then stopped at the old `PROOF_HEAD`; the run below reused those sources), every module the set's theorems need built, the certified bytes compared with `eth_getCode` on chain 274630, all 111 pinned statements elaborated, the axioms of all 45 theorems printed, and the 78 modules those theorems rest on replayed by `leanchecker`. The build reused Lake's artifact cache on that machine (the modules had been built there that day); the kernel replay checks every declaration of those modules again from the built files.

All 45 theorems in `set-3.7.0/lean/Axioms.lean` depend on `[propext, Classical.choice, Quot.sound]` and nothing else.

`SET=3.6.0 ./check.sh` on the same patches (the 3.6.0 proofs are unchanged by the 3.7.0 patches): PASS in 4 min 11 s, 42 theorems, 93 pinned statements, 62 modules replayed, the three runtimes identical to `eth_getCode` on chain 274663.

```
== host
cores 8, memory 30 GB, free disk 18 GB under ~/cp/w370

== sources: Blanc bdb298483ac6cf82e70732df378aa8b443f7ec1c plus lean/patches
reusing ~/cp/w370/blanc
ee54937 brainchain: set 3.7.0 board payment rule ported to the new bytes, windows through _closes and the confident slash gate
2f31c20 brainchain: set 3.7.0 gate, board and executor control, ported to the new bytes
be1b385 lift: register the guardian gate, task board and decision executor runtimes of brainchain contract set 3.7.0 on testnet
72004c2 brainchain: the brain key records only while its attestation is fresh, and only the owner sets the age within bounds
71a72f2 lift: register the decision log runtime of brainchain contract set 3.7.0 on testnet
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
HEAD ee54937f05c3fd12e0fcdac2e92c0cca128f5518; toolchain leanprover/lean4:v4.35.0, dependency pins unchanged from Blanc
-- 0s

== lean toolchain
elan 4.4.0 (3cc76985a 2026-11-18)
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
-- 0s

== mathlib cache
Decompressed 9030 already-cached file(s)
Completed successfully in 25617 ms!
-- 65s

== build the BrainChain modules (log: ~/cp/w370/logs/build.log)
Build completed successfully (1308 jobs).
-- 2s

== trust surface: no sorry, admit, native_decide, implemented_by, extern, axiom, opaque or unsafe
137 Lean modules added by the patches, plus the set's Claims.lean: clean
-- 0s

== the certified bytes are the deployed contracts
gate: certified bytes 1480, sha256 37fc4572abd6b60802c0c0ebd5f4da6b57b36725702a6859e440e6743480a325
gate: eth_getCode(0xF5F004c9B5485bf0e96646ccf76bCdAC5Eec4A1C) on chain 274630 is identical
board: certified bytes 18382, sha256 71cedf7f3d9c5b33728f4abe1260bdccbb4e321c5522144d34a9e3d6f9b5efd0
board: eth_getCode(0x3927a2df39A0704573D1C00D0C11e3F77fff93Ec) on chain 274630 is identical
executor: certified bytes 10011, sha256 21481104388a0412b43088c1a11edbdc5a8ba62f1b5c9e763db7e060253c06ae
executor: eth_getCode(0xa8422146BB0A66669f43e19460b793A1D375Ad8e) on chain 274630 is identical
log: certified bytes 6161, sha256 9be40336fa099c9a7be8a6759878540e8f3661777a1783d00c2723ce9df8f76f
log: eth_getCode(0x38143da17afAE4C994427744315348c904913B86) on chain 274630 is identical
-- 8s

== exact statements (set-3.7.0/lean/Claims.lean)
111 pinned statements match the theorems
-- 11s

== axioms (set-3.7.0/lean/Axioms.lean)
45 theorems, none beyond propext, Classical.choice and Quot.sound
-- 3s

== kernel replay with leanchecker (78 modules, 4 at a time)
-- 303s

PASS: contract set 3.7.0, 45 theorems about BrainChain contracts on chain 274630, on bytes identical to the chain, in 6 min 32 s
```

## Statement mutants

`python3 -I <repo>/set-3.7.0/controls/statement-mutants.py` from `~/cp/w370/blanc`, 14:54 to 15:40 UTC: 117 of 117 rejected. They are the 115 of 3.6.0 and the DecisionLog (the owners' account, the DecisionLog or a selector moved by one, a seat read from the wrong slot, a payee, a refund recipient or a ruling flag replaced, a record read from the wrong mapping, among others), read against the 3.7.0 modules, and two for 3.7.0: the task records read from mapping slot 10, the 3.6.0 slot (S116), and `closes116_returned` claiming that only slot 0 reads as before (S117). 95 fail with a type error or a failed tactic; 18 (S016, S027, S032, S040, S049, S053, S056, S062, S063, S079, S082, S083, S084, S088, S089, S094, S102, S116) by the elaborator's step budget and 4 (S017, S037, S061, S092) by its recursion limit, rather than a type error, as several of their 3.6.0 counterparts did.
