#!/usr/bin/env python3
"""Writes the kit.json of each contract set 3.7.0 kit from the set's current state.

    python3 -I set-3.7.0/kits/make-kits.py COMMIT TREE BLOCK [BLANC]

COMMIT is the repository commit whose lean/patches the kits fetch (it must be pushed), TREE the
tree hash of the patched Blanc tree at PROOF_HEAD (`git -C work/blanc rev-parse HEAD^{tree}`),
BLOCK the block the kits name, BLANC that patched tree (default work/blanc). The chain, the
addresses and the bytes come from set.sh and onchain/. Each kit builds only the set modules its
Challenge.lean imports, directly or through other modules; Challenge.lean and the solutions are
left as they are.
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


def closure(blanc: pathlib.Path, roots: list[str]) -> set[str]:
    seen, todo = set(), list(roots)
    while todo:
        mod = todo.pop()
        src = blanc / (mod.replace(".", "/") + ".lean")
        if mod in seen or not src.exists():
            continue
        seen.add(mod)
        todo += re.findall(r"^import (\S+)", src.read_text(), re.M)
    return seen


def main() -> None:
    commit, tree, block = sys.argv[1], sys.argv[2], int(sys.argv[3])
    blanc = pathlib.Path(sys.argv[4]) if len(sys.argv) > 4 else ROOT / "work" / "blanc"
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
        if name not in rows:
            # On mainnet the set keeps the WorkerStaking already deployed there, so set.sh has no row for it and its
            # kit keeps naming the testnet contract its theorems speak of.
            print(f"{name}: no {chain} address in set.sh, kit left as it is")
            continue
        code = bytes.fromhex((SET / "onchain" / f"{name}-runtime.hex").read_text().strip().removeprefix("0x"))
        challenge = (KITS / name / "Challenge.lean").read_bytes()
        needed = closure(blanc, re.findall(r"^import (\S+)", challenge.decode(), re.M))
        kit_modules = [m for m in modules if m in needed]
        if not kit_modules:
            sys.exit(f"{name}: no set module found under {blanc}")
        ref = (KITS / name / "solutions" / f"{decl}.lean").read_bytes()
        kit = {"format": 2, "name": f"brainchain-370-{name}",
               "contract": {"chainId": chain, "address": rows[name], "block": block,
                            "codeSha256": hashlib.sha256(code).hexdigest(), "codeBytes": len(code)},
               "model": {"repo": "https://github.com/skbaek/blanc.git",
                         "base": "bdb298483ac6cf82e70732df378aa8b443f7ec1c", "patches": patches, "head": head,
                         "tree": tree, "library": "Blanc", "code": CODE[name], "modules": kit_modules},
               "challenge": {"sha256": hashlib.sha256(challenge).hexdigest(), "bytes": len(challenge)},
               "reference": {"decl": re.search(rb"type_of% @(\S+)", ref).group(1).decode(),
                             "sha256": hashlib.sha256(ref).hexdigest(), "bytes": len(ref)}}
        (KITS / name / "kit.json").write_text(json.dumps(kit, indent=2) + "\n")
        print(f"{name}: chain {chain}, {rows[name]}, {len(kit_modules)} modules, reference {kit['reference']['decl']}")


if __name__ == "__main__":
    main()
