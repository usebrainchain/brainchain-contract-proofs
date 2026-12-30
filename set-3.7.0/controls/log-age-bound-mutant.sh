#!/usr/bin/env bash
# Bytecode mutant: the final 3.7.0 DecisionLog's runtime with one byte changed so that
# setMaxAttestationAge accepts an age from 96 seconds instead of 6 hours (the PUSH2 operand 0x5460
# at 0x1126 becomes 0x0060; the earlier log bytes, in controls/, have it at 0x1112). The mutant still
# yields a checked certificate and the freshness proof of `record` still holds on it; the bounds
# proof, run unchanged against it, must fail. Run from the patched Blanc tree (work/blanc after
# SET=3.7.0 ./check.sh).
set -euo pipefail
DIR=Blanc/Lift/BrainChain/LogMut
tmp=$(mktemp -d)
trap 'rm -rf "$DIR" "$tmp"' EXIT
python3 -I - "$tmp" <<'PY'
import hashlib, json, sys
tmp = sys.argv[1]
code = bytearray(bytes.fromhex(open("scripts/lift/inputs/brainchain-log-runtime.hex").read().strip()))
assert code[0x1126] == 0x61 and code[0x1127] == 0x54 and code[0x1128] == 0x60, "unexpected bytes at 0x1126"
code[0x1127] = 0x00
open(f"{tmp}/mutant.hex", "w").write(code.hex())
reg = json.load(open("scripts/lift/certificates.json"))
row = dict(next(r for r in reg["certificates"] if r["id"] == "brainchain-log"))
row.pop("ws", None)
row["id"] = "brainchain-log-mutant"
row["input"] = dict(row["input"], hex=f"{tmp}/mutant.hex",
                    file_sha256=hashlib.sha256(code.hex().encode()).hexdigest(),
                    runtime_sha256=hashlib.sha256(code).hexdigest())
row["namespace"] = "Blanc.Lift.BrainChain.LogMut"
row["cert"] = row["cert"].replace("/Log/", "/LogMut/")
row["check"] = dict(row["check"], path=row["check"]["path"].replace("/Log/", "/LogMut/"))
row["jumps"] = dict(row["jumps"], path=row["jumps"]["path"].replace("/Log/", "/LogMut/"))
json.dump(dict(reg, certificates=[row]), open(f"{tmp}/registry.json", "w"), indent=2)
print("mutant sha256", hashlib.sha256(code).hexdigest())
PY
mkdir -p "$DIR"
python3 scripts/lift/lift.py --registry "$tmp/registry.json" --write >/dev/null
sed 's/Blanc\.Lift\.BrainChain\.Log\b/Blanc.Lift.BrainChain.LogMut/g' \
  Blanc/Lift/BrainChain/Log/Guards.lean > "$tmp/Guards.lean"
lake build Blanc.Lift.BrainChain.LogMut.Jumps >"$tmp/build.log" 2>&1 ||
  { tail -20 "$tmp/build.log"; echo "FAIL: the mutant's certificate does not check"; exit 1; }
echo "the mutant's certificate checks against the mutated bytes (cert_check, jumps_ok)"
python3 -I - "$tmp/Guards.lean" "$tmp/Fresh.lean" <<'PY'
import sys
src = open(sys.argv[1]).read()
start = src.index("include project in\n/-- `setMaxAttestationAge`'s body")
end = src.index("end Bodies")
src = src[:start] + src[end:]
a = src.index("include project in\ntheorem setMaxAttestationAge_entry")
b = src.index("end Walks")
src = src[:a] + src[b:]
a = src.index("/-- **Only the owner sets")
b = src.index("end Blanc.Lift.BrainChain.LogMut")
open(sys.argv[2], "w").write(src[:a] + src[b:])
PY
lake env lean "$tmp/Fresh.lean" >"$tmp/fresh.log" 2>&1 ||
  { head -20 "$tmp/fresh.log"; echo "FAIL: the freshness proof does not hold on the mutant"; exit 1; }
echo "record_requires_fresh_attestation still holds on the mutant"
if lake env lean "$tmp/Guards.lean" >"$tmp/proof.log" 2>&1; then
  echo "FAIL: the bounds proof goes through on the mutant"; exit 1
fi
echo "the bounds proof fails on the mutant:"
grep "error" "$tmp/proof.log" | sed "s|$tmp/||" | head -3 | cut -c1-140
