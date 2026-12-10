#!/usr/bin/env bash
# Bytecode mutant: the task board's runtime with one byte changed so that `rule` settles with a
# different word than the ruling's flag (the DUP5 at 0x14da, which copies the flag for the settlement
# call, becomes DUP4). The mutant still yields a checked certificate and the ruling check and every
# earlier walk still go through; the proof of the ruling's settlement, run unchanged against it, must
# fail. Run from the patched Blanc tree (work/blanc after SET=3.7.0 ./check.sh).
set -euo pipefail
DIR=Blanc/Lift/BrainChain/V370/BoardMut
tmp=$(mktemp -d)
trap 'rm -rf "$DIR" "$tmp"' EXIT
python3 -I - "$tmp" <<'PY'
import hashlib, json, sys
tmp = sys.argv[1]
code = bytearray(bytes.fromhex(open("scripts/lift/inputs/brainchain-370-board-runtime.hex").read().strip()))
assert code[0x14d5] == 0x61 and code[0x14d9] == 0x86 and code[0x14da] == 0x84
code[0x14da] = 0x83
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
for f in Transfer Settle Finalize Pay PaySettle FinalizePay FinalizeRuled Bond Ruling RuleWalk; do
  sed 's/Blanc\.Lift\.BrainChain\.V370\.Board/Blanc.Lift.BrainChain.V370.BoardMut/g' \
    Blanc/Lift/BrainChain/V370/Board/$f.lean > "$DIR/$f.lean"
done
lake build Blanc.Lift.BrainChain.V370.BoardMut.Ruling >"$tmp/build.log" 2>&1 ||
  { tail -20 "$tmp/build.log"; echo "FAIL: the mutant's certificate or the settlement walks do not build"; exit 1; }
echo "the mutant's certificate checks, and the settlement lemmas, the bond payout and the ruling check still hold on it"
if lake env lean "$DIR/RuleWalk.lean" >"$tmp/proof.log" 2>&1; then
  echo "FAIL: the ruling settlement proof goes through on the mutant"; exit 1
fi
echo "the proof of the ruling settlement fails on the mutant:"
grep "error" "$tmp/proof.log" | sed "s|$DIR/||" | head -3 | cut -c1-140
