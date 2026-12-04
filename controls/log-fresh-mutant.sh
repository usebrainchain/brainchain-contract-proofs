#!/usr/bin/env bash
# Bytecode mutant: the testnet DecisionLog's runtime with one opcode changed so that `record` skips
# its freshness check (the ISZERO at 0xb57, which tests the attestation verifier for zero, becomes
# NOT, so the check jumps past the age comparison whatever the verifier is). The mutant still
# yields a checked certificate and the bounds proof of setMaxAttestationAge still holds on it; the
# freshness proof, run unchanged against it, must fail. Run from the patched Blanc tree (work/blanc
# after ./check.sh).
set -euo pipefail
DIR=Blanc/Lift/BrainChain/LogMut
tmp=$(mktemp -d)
trap 'rm -rf "$DIR" "$tmp"' EXIT
python3 -I - "$tmp" <<'PY'
import hashlib, json, sys
tmp = sys.argv[1]
code = bytearray(bytes.fromhex(open("scripts/lift/inputs/brainchain-log-runtime.hex").read().strip()))
assert code[0xb56] == 0x16 and code[0xb57] == 0x15 and code[0xb58] == 0x80, "unexpected bytes at 0xb56"
code[0xb57] = 0x19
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
python3 -I - "$tmp/Guards.lean" "$tmp/Bounds.lean" <<'PY'
import sys
src = open(sys.argv[1]).read()
cut = src.index("include project in\n/-- `record`'s body")
cut = src.rfind("set_option maxHeartbeats", 0, cut)
start = src.index("include project in\n/-- `setMaxAttestationAge`'s body")
walks = src.index("section Walks")
rec_entry = src.index("include project in\ntheorem record_entry")
age_entry = src.index("include project in\ntheorem setMaxAttestationAge_entry")
thms = src.index("/-! ## The theorems -/")
rec_thm = src.index("/-- **The brain key records only")
age_thm = src.index("/-- **Only the owner sets")
out = (src[:cut] + src[start:walks] + src[walks:rec_entry] + src[age_entry:thms] + src[thms:rec_thm]
       + src[age_thm:])
open(sys.argv[2], "w").write(out)
PY
lake env lean "$tmp/Bounds.lean" >"$tmp/bounds.log" 2>&1 ||
  { cat "$tmp/bounds.log" | head -20; echo "FAIL: the bounds proof does not hold on the mutant"; exit 1; }
echo "setMaxAttestationAge_requires_owner_in_bounds still holds on the mutant"
if lake env lean "$tmp/Guards.lean" >"$tmp/proof.log" 2>&1; then
  echo "FAIL: the freshness proof goes through on the mutant"; exit 1
fi
echo "the freshness proof fails on the mutant:"
grep "error" "$tmp/proof.log" | sed "s|$tmp/||" | head -3 | cut -c1-140
