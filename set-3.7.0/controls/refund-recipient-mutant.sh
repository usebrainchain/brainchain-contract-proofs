#!/usr/bin/env bash
# Bytecode mutant: the task board's runtime with one byte changed so that a refund reads its
# recipient from another stack item (the DUP4 at 0x30c8 of the refund arm of _settle becomes DUP3).
# The mutant still yields a checked certificate and the transfer helper's proof still goes through;
# the proof of the settlement, run unchanged against it, must fail. Run from the patched Blanc tree
# (work/blanc after SET=3.7.0 ./check.sh).
set -euo pipefail
DIR=Blanc/Lift/BrainChain/V370/BoardMut
tmp=$(mktemp -d)
trap 'rm -rf "$DIR" "$tmp"' EXIT
python3 -I - "$tmp" <<'PY'
import hashlib, json, sys
tmp = sys.argv[1]
code = bytearray(bytes.fromhex(open("scripts/lift/inputs/brainchain-370-board-runtime.hex").read().strip()))
assert code[0x30c7] == 0x5b and code[0x30c8] == 0x83 and code[0x30c9] == 0x54
code[0x30c8] = 0x82
open(f"{tmp}/mutant.hex", "w").write(code.hex())
reg = json.load(open("scripts/lift/certificates.json"))
row = dict(next(r for r in reg["certificates"] if r["id"] == "brainchain-370-board"))
row.pop("ws", None)
row["id"] = "brainchain-board-mutant"
row["input"] = dict(row["input"], hex=f"{tmp}/mutant.hex",
                    file_sha256=hashlib.sha256(code.hex().encode()).hexdigest(),
                    runtime_sha256=hashlib.sha256(code).hexdigest())
row["namespace"] = "Blanc.Lift.BrainChain.V370.BoardMut"
for key in ("cert",):
    row[key] = row[key].replace("/Board/", "/BoardMut/")
row["check"] = dict(row["check"], path=row["check"]["path"].replace("/Board/", "/BoardMut/"))
row["jumps"] = dict(row["jumps"], path=row["jumps"]["path"].replace("/Board/", "/BoardMut/"))
json.dump(dict(reg, certificates=[row]), open(f"{tmp}/registry.json", "w"), indent=2)
print("mutant sha256", hashlib.sha256(code).hexdigest())
PY
mkdir -p "$DIR"
python3 scripts/lift/lift.py --registry "$tmp/registry.json" --write >/dev/null
for f in Transfer Settle; do
  sed 's/Blanc\.Lift\.BrainChain\.V370\.Board/Blanc.Lift.BrainChain.V370.BoardMut/g' \
    Blanc/Lift/BrainChain/V370/Board/$f.lean > "$DIR/$f.lean"
done
lake build Blanc.Lift.BrainChain.V370.BoardMut.Transfer >"$tmp/build.log" 2>&1 ||
  { tail -20 "$tmp/build.log"; echo "FAIL: the mutant's certificate or the transfer helper do not build"; exit 1; }
echo "the mutant's certificate checks, and safeTransfer_call still holds on it"
if lake env lean "$DIR/Settle.lean" >"$tmp/proof.log" 2>&1; then
  echo "FAIL: the settlement proof goes through on the mutant"; exit 1
fi
echo "the proof of the refund arm fails on the mutant:"
grep "error" "$tmp/proof.log" | sed "s|$DIR/||" | head -3 | cut -c1-140
