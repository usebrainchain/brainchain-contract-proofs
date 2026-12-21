#!/usr/bin/env bash
# Bytecode mutant: the task board's runtime with one byte changed so that the token transfer helper
# encodes a different function selector (the PUSH4 0xa9059cbb at 0x4388 pushes 0xa8059cbb). The
# mutant still yields a checked certificate; the proof of safeTransfer_call, run unchanged against
# it, must fail. Run from the patched Blanc tree (work/blanc after SET=3.7.0 ./check.sh).
set -euo pipefail
DIR=Blanc/Lift/BrainChain/V370/BoardMut
tmp=$(mktemp -d)
trap 'rm -rf "$DIR" "$tmp"' EXIT
python3 -I - "$tmp" <<'PY'
import hashlib, json, sys
tmp = sys.argv[1]
code = bytearray(bytes.fromhex(open("scripts/lift/inputs/brainchain-370-board-runtime.hex").read().strip()))
assert code[0x4388] == 0x63 and code[0x4389] == 0xa9 and code[0x438a] == 0x05
code[0x4389] = 0xa8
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
sed 's/Blanc\.Lift\.BrainChain\.V370\.Board/Blanc.Lift.BrainChain.V370.BoardMut/g' \
  Blanc/Lift/BrainChain/V370/Board/Transfer.lean > "$DIR/Transfer.lean"
lake build Blanc.Lift.BrainChain.V370.BoardMut.Jumps >"$tmp/build.log" 2>&1 ||
  { tail -20 "$tmp/build.log"; echo "FAIL: the mutant's certificate does not build"; exit 1; }
echo "the mutant's certificate checks"
if lake env lean "$DIR/Transfer.lean" >"$tmp/proof.log" 2>&1; then
  echo "FAIL: safeTransfer_call goes through on the mutant"; exit 1
fi
echo "the proof of safeTransfer_call fails on the mutant:"
grep "error" "$tmp/proof.log" | sed "s|$DIR/||" | head -3 | cut -c1-140
