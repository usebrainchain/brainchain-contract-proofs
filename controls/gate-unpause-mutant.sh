#!/usr/bin/env bash
# Bytecode mutant: the gate's runtime with one opcode changed so that setPaused's check always
# passes (ISZERO at 0x239, the branch that decides "caller is the Safe, or the watcher pausing",
# becomes NOT). The mutant still yields a checked certificate; the guard proofs, run unchanged
# against it, must fail. Run from the patched Blanc tree (work/blanc after ./check.sh).
set -euo pipefail
ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
DIR=Blanc/Lift/BrainChain/GateMut
trap 'rm -rf "$DIR" "$tmp"' EXIT
tmp=$(mktemp -d)
python3 -I - "$tmp/mutant.hex" <<'PY'
import hashlib, sys
code = bytearray(bytes.fromhex(open("scripts/lift/inputs/brainchain-gate-runtime.hex").read().strip()))
assert code[0x238] == 0x5b and code[0x239] == 0x15, "unexpected bytes at 0x238"
code[0x239] = 0x19
open(sys.argv[1], "w").write(code.hex())
print("mutant sha256", hashlib.sha256(code).hexdigest())
PY
sha=$(python3 -I -c 'import hashlib,sys; print(hashlib.sha256(bytes.fromhex(open(sys.argv[1]).read())).hexdigest())' "$tmp/mutant.hex")
mkdir -p "$DIR"
python3 scripts/lift/lift.py --hex "$tmp/mutant.hex" --sha256 "$sha" --namespace Blanc.Lift.BrainChain.GateMut \
  --fold --cert-out "$DIR/Cert.lean" --check-out "$DIR/Check.lean" --jumps-out "$DIR/Jumps.lean" \
  --check-literal-tries --check-split-nodes 1000 --check-ranges 600 --memret off >/dev/null
sed -i.bak 's/^import Blanc.Lift.BrainChain.Gate.Cert$/import Blanc.Lift.BrainChain.GateMut.Cert/;s/^import Blanc.Lift.BrainChain.Gate.Check$/import Blanc.Lift.BrainChain.GateMut.Check/' "$DIR"/*.lean
lake build Blanc.Lift.BrainChain.GateMut.Jumps >"$tmp/build.log" 2>&1 || { tail -20 "$tmp/build.log"; echo "FAIL: the mutant's certificate does not check"; exit 1; }
echo "the mutant's certificate checks against the mutated bytes (cert_check, jumps_ok)"
sed 's/Blanc.Lift.BrainChain.Gate.Jumps/Blanc.Lift.BrainChain.GateMut.Jumps/;s/namespace Blanc.Lift.BrainChain.Gate$/namespace Blanc.Lift.BrainChain.GateMut/;s/end Blanc.Lift.BrainChain.Gate$/end Blanc.Lift.BrainChain.GateMut/' \
  Blanc/Lift/BrainChain/Gate/Guards.lean > "$tmp/Guards.lean"
if lake env lean "$tmp/Guards.lean" >"$tmp/proof.log" 2>&1; then
  echo "FAIL: the guard proofs go through on the mutant"; exit 1
fi
echo "the guard proofs fail on the mutant:"
grep -n "error" "$tmp/proof.log" | sed "s|$tmp/||" | cut -c1-140
grep -q "setPaused_body\|Guards.lean:3[0-9][0-9]" "$tmp/proof.log" || true
