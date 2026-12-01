#!/usr/bin/env bash
# Rebuilds the contracts from usebrainchain/brainchain at tag v3.6.0 with Foundry (solc 0.8.24,
# optimizer 200 runs, as the repository's foundry.toml sets) and compares each runtime with
# onchain/: identical once the immutables are filled in from the deployed bytes, up to the CBOR
# metadata hash, which records the build's file paths. The proofs never use the source.
# Needs git, forge and python3.
set -euo pipefail
ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
DIR=${DIR:-$(mktemp -d)}
git clone -q --depth 1 --branch v3.6.0 https://github.com/usebrainchain/brainchain.git "$DIR/brainchain"
(cd "$DIR/brainchain" && git submodule update -q --init --depth 1 &&
  forge build -q --skip test --skip script --extra-output evm.deployedBytecode.immutableReferences)
for pair in GuardianGate:gate TaskBoard:board DecisionExecutor:executor; do
  python3 -I - "$DIR/brainchain/out/${pair%%:*}.sol/${pair%%:*}.json" "$ROOT/onchain/${pair##*:}-runtime.hex" "${pair%%:*}" <<'PY'
import json, sys
art = json.load(open(sys.argv[1]))
deployed = bytes.fromhex(open(sys.argv[2]).read().strip().removeprefix("0x"))
built = bytes.fromhex(art["deployedBytecode"]["object"][2:])
filled = bytearray(built)
for refs in art["deployedBytecode"].get("immutableReferences", {}).values():
    for r in refs:
        filled[r["start"]:r["start"] + r["length"]] = deployed[r["start"]:r["start"] + r["length"]]
cut = lambda b: b[:len(b) - ((b[-2] << 8) | b[-1]) - 2]
same = len(built) == len(deployed) and cut(bytes(filled)) == cut(deployed)
print(f"{sys.argv[3]}: {len(built)} bytes built, {len(deployed)} deployed, "
      f"{'identical' if same else 'DIFFERENT'} with immutables filled in, metadata aside")
sys.exit(0 if same else 1)
PY
done
