#!/usr/bin/env bash
# Bytecode mutant: the task board's runtime with one byte changed so that a graded task's settlement
# reads its accepted flag from byte 24 of the record's second word instead of byte 25 (the PUSH1 0x19
# at 0x978 of finalize's graded arm becomes 0x18). The mutant still yields a checked certificate and
# the settlement lemmas still go through; the proof of the graded and disputed walks, run unchanged
# against it, must fail. Run from the patched Blanc tree (work/blanc after SET=3.7.0 ./check.sh).
set -euo pipefail
DIR=Blanc/Lift/BrainChain/V370/BoardMut
tmp=$(mktemp -d)
trap 'rm -rf "$DIR" "$tmp"' EXIT
python3 -I - "$tmp" <<'PY'
import hashlib, json, sys
tmp = sys.argv[1]
code = bytearray(bytes.fromhex(open("scripts/lift/inputs/brainchain-370-board-runtime.hex").read().strip()))
assert code[0x978] == 0x60 and code[0x979] == 0x19 and code[0x97a] == 0x90
code[0x979] = 0x18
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
for f in Transfer Settle Finalize Pay PaySettle FinalizePay; do
  sed 's/Blanc\.Lift\.BrainChain\.V370\.Board/Blanc.Lift.BrainChain.V370.BoardMut/g' \
    Blanc/Lift/BrainChain/V370/Board/$f.lean > "$DIR/$f.lean"
done
lake build Blanc.Lift.BrainChain.V370.BoardMut.PaySettle Blanc.Lift.BrainChain.V370.BoardMut.Finalize >"$tmp/build.log" 2>&1 ||
  { tail -20 "$tmp/build.log"; echo "FAIL: the mutant's certificate or the settlement lemmas do not build"; exit 1; }
echo "the mutant's certificate checks, and the settlement lemmas and the refund walk still hold on it"
if lake env lean "$DIR/FinalizePay.lean" >"$tmp/proof.log" 2>&1; then
  echo "FAIL: the graded and disputed walks go through on the mutant"; exit 1
fi
echo "the proofs of the graded and disputed walks fail on the mutant:"
grep "error" "$tmp/proof.log" | sed "s|$DIR/||" | head -3 | cut -c1-140
