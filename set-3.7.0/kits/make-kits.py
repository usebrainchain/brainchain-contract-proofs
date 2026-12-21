#!/usr/bin/env python3
"""Writes the kit.json of each contract set 3.7.0 kit from the set's current state.

    python3 -I set-3.7.0/kits/make-kits.py COMMIT TREE BLOCK

COMMIT is the repository commit whose lean/patches the kits fetch (it must be pushed), TREE the
tree hash of the patched Blanc tree at PROOF_HEAD (`git -C work/blanc rev-parse HEAD^{tree}`),
BLOCK the block the kits name. The chain, the addresses and the bytes come from set.sh and
onchain/; each kit's Challenge.lean and solutions are left as they are.
"""
import hashlib
import json
import pathlib
import re
import sys

KITS = pathlib.Path(__file__).resolve().parent
SET = KITS.parent
ROOT = SET.parent
CODE = {"gate": "Blanc.Lift.BrainChain.V370.Gate.code", "board": "Blanc.Lift.BrainChain.V370.Board.code",
        "executor": "Blanc.Lift.BrainChain.V370.Executor.code", "log": "Blanc.Lift.BrainChain.Log.code",
        "staking": "Blanc.Lift.BrainChain.V370.Staking.code"}
REFERENCE = {"gate": "setPaused_requires_safe_or_watcher", "board": "setPaused_requires_guardian_or_owner",
             "executor": "clearVeto_requires_admin", "log": "record_requires_fresh_attestation",
             "staking": "setSlasher_requires_owner"}


def main() -> None:
    commit, tree, block = sys.argv[1], sys.argv[2], int(sys.argv[3])
    setsh = (SET / "set.sh").read_text()
    chain = int(re.search(r"^CHAIN_DEC=(\d+)", setsh, re.M).group(1))
    rows = {r[0]: r[1] for r in (l.split() for l in re.findall(r'^  "([^"]+)"$', setsh, re.M))}
    modules = re.search(r"^MODULES=\((.*?)^\)", setsh, re.M | re.S).group(1).split()
    if not modules:
        sys.exit("set.sh lists no modules")
    head = re.search(r"^PROOF_HEAD=(\w+)", (ROOT / "check.sh").read_text(), re.M).group(1)
    patches = []
    for p in sorted((ROOT / "lean/patches").glob("*.patch")):
        b = p.read_bytes()
        patches.append({"sha256": hashlib.sha256(b).hexdigest(), "bytes": len(b),
                        "url": "https://raw.githubusercontent.com/usebrainchain/brainchain-contract-proofs/"
                               f"{commit}/lean/patches/{p.name}"})
    for name, decl in REFERENCE.items():
        code = bytes.fromhex((SET / "onchain" / f"{name}-runtime.hex").read_text().strip().removeprefix("0x"))
        challenge = (KITS / name / "Challenge.lean").read_bytes()
        ref = (KITS / name / "solutions" / f"{decl}.lean").read_bytes()
        kit = {"format": 2, "name": f"brainchain-370-{name}",
               "contract": {"chainId": chain, "address": rows[name], "block": block,
                            "codeSha256": hashlib.sha256(code).hexdigest(), "codeBytes": len(code)},
               "model": {"repo": "https://github.com/skbaek/blanc.git",
                         "base": "bdb298483ac6cf82e70732df378aa8b443f7ec1c", "patches": patches, "head": head,
                         "tree": tree, "library": "Blanc", "code": CODE[name], "modules": modules},
               "challenge": {"sha256": hashlib.sha256(challenge).hexdigest(), "bytes": len(challenge)},
               "reference": {"decl": re.search(rb"type_of% @(\S+)", ref).group(1).decode(),
                             "sha256": hashlib.sha256(ref).hexdigest(), "bytes": len(ref)}}
        (KITS / name / "kit.json").write_text(json.dumps(kit, indent=2) + "\n")
        print(f"{name}: chain {chain}, {rows[name]}, reference {kit['reference']['decl']}")


if __name__ == "__main__":
    main()
