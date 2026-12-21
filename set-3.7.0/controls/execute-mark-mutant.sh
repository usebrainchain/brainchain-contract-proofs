#!/usr/bin/env bash
# Bytecode mutant: the executor's runtime with one byte changed so that execute writes the
# change's record word with `executed` left at 0 (the PUSH1 0x01 at 0x1911, whose word is shifted
# into byte 8 and OR-ed in, pushes 0x00 instead). The mutant still yields a checked certificate and
# the open-change theorem still goes through on it; the proof of execute_marks_before_calls
# (Executor/Marks.lean), run unchanged against it, must fail. Run from the patched Blanc tree (work/blanc after SET=3.7.0 ./check.sh).
set -euo pipefail
DIR=Blanc/Lift/BrainChain/V370/ExecMut
tmp=$(mktemp -d)
trap 'rm -rf "$DIR" "$tmp"' EXIT
python3 -I - "$tmp" <<'PY'
import hashlib, json, sys
tmp = sys.argv[1]
code = bytearray(bytes.fromhex(open("scripts/lift/inputs/brainchain-370-executor-runtime.hex").read().strip()))
assert code[0x1911] == 0x60 and code[0x1912] == 0x01 and code[0x1913] == 0x60 and code[0x1914] == 0x40
code[0x1912] = 0x00
open(f"{tmp}/mutant.hex", "w").write(code.hex())
reg = json.load(open("scripts/lift/certificates.json"))
row = dict(next(r for r in reg["certificates"] if r["id"] == "brainchain-370-executor"))
row.pop("ws", None)
row["id"] = "brainchain-executor-mutant"
row["input"] = dict(row["input"], hex=f"{tmp}/mutant.hex",
                    file_sha256=hashlib.sha256(code.hex().encode()).hexdigest(),
                    runtime_sha256=hashlib.sha256(code).hexdigest())
row["namespace"] = "Blanc.Lift.BrainChain.V370.ExecMut"
for key in ("cert",):
    row[key] = row[key].replace("/Executor/", "/ExecMut/")
row["check"] = dict(row["check"], path=row["check"]["path"].replace("/Executor/", "/ExecMut/"))
row["jumps"] = dict(row["jumps"], path=row["jumps"]["path"].replace("/Executor/", "/ExecMut/"))
json.dump(dict(reg, certificates=[row]), open(f"{tmp}/registry.json", "w"), indent=2)
print("mutant sha256", hashlib.sha256(code).hexdigest())
PY
mkdir -p "$DIR"
python3 scripts/lift/lift.py --registry "$tmp/registry.json" --write >/dev/null
for f in Guards Execute Marks; do
  sed 's/Blanc\.Lift\.BrainChain\.V370\.Executor/Blanc.Lift.BrainChain.V370.ExecMut/g' \
    Blanc/Lift/BrainChain/V370/Executor/$f.lean > "$DIR/$f.lean"
done
lake build Blanc.Lift.BrainChain.V370.ExecMut.Execute >"$tmp/build.log" 2>&1 ||
  { tail -20 "$tmp/build.log"; echo "FAIL: the mutant's certificate or the open-change proofs do not build"; exit 1; }
echo "the mutant's certificate checks, and execute_requires_open_change still holds on it"
if lake env lean "$DIR/Marks.lean" >"$tmp/proof.log" 2>&1; then
  echo "FAIL: execute_marks_before_calls goes through on the mutant"; exit 1
fi
echo "the proof of execute_marks_before_calls fails on the mutant:"
grep "error" "$tmp/proof.log" | sed "s|$DIR/||" | head -3 | cut -c1-140
