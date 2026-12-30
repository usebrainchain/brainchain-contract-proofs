#!/usr/bin/env bash
# Rebuilds the DecisionLog of contract set 3.7.0 from a checkout of usebrainchain/brainchain with
# Foundry (solc 0.8.24, optimizer 200 runs, EVM cancun, as its foundry.toml sets) and compares the
# runtime with onchain/log-runtime.hex: identical up to the CBOR metadata hash, which records the
# build's file paths. The contract has no immutables. The proofs never use the source.
# Usage: scripts/rebuild-log.sh <checkout>. Needs forge and python3.
set -euo pipefail
ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
SRC=${1:?usage: $0 <brainchain checkout>}
DIR=$(mktemp -d)
trap 'rm -rf "$DIR"' EXIT
cp "$SRC/foundry.toml" "$DIR/"
mkdir -p "$DIR/src" && cp "$SRC/src/DecisionLog.sol" "$DIR/src/"
(cd "$DIR" && forge build -q --skip test --skip script)
python3 -I - "$DIR/out/DecisionLog.sol/DecisionLog.json" "$ROOT/onchain/log-runtime.hex" <<'PY'
import hashlib, json, sys
art = json.load(open(sys.argv[1]))
deployed = bytes.fromhex(open(sys.argv[2]).read().strip().removeprefix("0x"))
built = bytes.fromhex(art["deployedBytecode"]["object"][2:])
cut = lambda b: b[:len(b) - ((b[-2] << 8) | b[-1]) - 2]
same = len(built) == len(deployed) and cut(built) == cut(deployed)
print(f"DecisionLog: {len(built)} bytes built, {len(deployed)} deployed, "
      f"{'identical' if same else 'DIFFERENT'} up to the metadata hash; "
      f"built sha256 {hashlib.sha256(built).hexdigest()}")
sys.exit(0 if same else 1)
PY
