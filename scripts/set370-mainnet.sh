#!/usr/bin/env bash
# Moves the contract set 3.7.0 proofs from the set's testnet deployment to its mainnet deployment.
#
#   scripts/set370-mainnet.sh GATE BOARD EXECUTOR LOG
#
# GATE, BOARD, EXECUTOR and LOG are the mainnet addresses of the set's GuardianGate, TaskBoard,
# DecisionExecutor and DecisionLog. Run it on the machine that ran `SET=3.7.0 ./check.sh`: it edits
# that run's patched Blanc tree ($WORK/blanc, at the PROOF_HEAD check.sh pins) and this repository.
#
# The proofs carry over only if the mainnet bytes are the testnet bytes with other immutables. The
# script reads each runtime with eth_getCode on chain 274663 and stops unless it has the testnet
# runtime's length and differs from it only inside the 20-byte windows where the testnet runtime
# holds one of its immutables, or inside the CBOR metadata trailer. The mainnet immutables are then
# read from the mainnet bytes themselves, at those windows: the proofs take them as deployed.
#
# What it changes:
#   set-3.7.0/onchain/*.hex       the mainnet runtimes
#   set-3.7.0/set.sh              chain 274663, the mainnet addresses, sizes and hashes
#   set-3.7.0/lean/Claims.lean    pinned immutables (the owners' account, the DecisionLog, the token, staking)
#   set-3.7.0/kits, controls      the same values in the kits' statements and the statement mutants
#   $WORK/blanc                   the lifter's inputs and registry rows, the regenerated certificates, and the
#                                 immutables in Blanc/Lift/BrainChain/V370, committed as one new patch
#   lean/patches/                 that patch, and check.sh's PROOF_HEAD
#   $WORK/blanc witnesses         Witness/V370's callees: the addresses the callers' bytes now hold (see below)
# The WorkerStaking is not moved: on mainnet the set keeps the staking contract already deployed there,
# an older build, which is lifted and proved on its own (set-3.7.0/README.md, "Mainnet", step 2); until
# then this script leaves set.sh without a staking row: check.sh does not compare the staking bytes
# with mainnet, and the staking theorems speak of the testnet contract only.
# Then run, from a fresh work directory: SET=3.7.0 WORK=<new dir> ./check.sh, the controls and the kits
# (set-3.7.0/README.md, "Mainnet").
#
# Environment: RPC_URL (default https://rpc.usebrainchain.com), WORK (default ./work). REHEARSE=<dir> reads
# the four runtimes from <dir>/{gate,board,executor,log}.hex instead of the chain, for a rehearsal.
set -euo pipefail

[[ $# == 4 ]] || { sed -n '2,4p' "$0"; exit 2; }
ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
WORK=${WORK:-$ROOT/work}
SRC=$WORK/blanc
RPC_URL=${RPC_URL:-https://rpc.usebrainchain.com}
SETDIR=$ROOT/set-3.7.0
fail() { printf 'FAIL: %s\n' "$*" >&2; exit 1; }

rpc() {
  curl -sS --fail --retry 3 -X POST -H 'Content-Type: application/json' \
    --data "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"$1\",\"params\":$2}" "$RPC_URL" |
    sed -n 's/.*"result":"\(0x[0-9a-fA-F]*\)".*/\1/p' | tr 'A-F' 'a-f'
}

head=$(sed -n 's/^PROOF_HEAD=//p' "$ROOT/check.sh")
[[ -d $SRC/.git && $(git -C "$SRC" rev-parse HEAD) == "$head" ]] ||
  fail "$SRC is not the patched tree at $head: run SET=3.7.0 ./check.sh with this WORK first"
git -C "$SRC" diff --quiet HEAD || fail "$SRC has local changes"
if [[ -z ${REHEARSE:-} ]]; then
  [[ $(rpc eth_chainId '[]') == 0x430e7 ]] || fail "$RPC_URL is not BrainChain mainnet (chain 274663)"
  block=$(rpc eth_blockNumber '[]')
else
  block=0x0
fi

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
names=(gate board executor log)
addrs=("$1" "$2" "$3" "$4")
for i in 0 1 2 3; do
  if [[ -n ${REHEARSE:-} ]]; then code=0x$(tr -d ' \n' < "$REHEARSE/${names[$i]}.hex"); else
    code=$(rpc eth_getCode "[\"${addrs[$i]}\",\"$block\"]"); fi
  [[ ${#code} -gt 2 ]] || fail "no code at ${addrs[$i]} on mainnet"
  printf '%s' "${code#0x}" > "$tmp/${names[$i]}.hex"
done

# Compare with the testnet runtimes and read the mainnet immutables; write the value map.
python3 -I - "$SETDIR" "$tmp" "$block" "${addrs[@]}" <<'PY'
import json, sys, hashlib
setdir, tmp, block = sys.argv[1], sys.argv[2], int(sys.argv[3], 16)
addrs = dict(zip(["gate", "board", "executor", "log"], sys.argv[4:]))
# The testnet immutables, by contract (the log has none).
IMM = {
    "gate": ["8d4b5d7e287ddf83c440a19b2dd6037f58723660", "d20f72a752fbdb136111e5c443e0ed4f94471b49",
             "fb8eeb3659083c65f465bc0b374135fe84f39cb0"],
    "board": ["c4ec72794bf3ce9ba1de4b38085464c2eb0cdcf2", "e6af592bd28ef095e5ba16af09efa03f7c5dee05",
              "f9c01ea26d1a6b993df7692f7fafb1f51fe3acb8", "b770d0dcaf48e463e37aa04651e82b9a442ea7f1"],
    "executor": ["e6af592bd28ef095e5ba16af09efa03f7c5dee05", "c4ec72794bf3ce9ba1de4b38085464c2eb0cdcf2"],
    "log": [],
}
values, rows = {}, []
for name, imms in IMM.items():
    t = bytes.fromhex(open(f"{setdir}/onchain/{name}-runtime.hex").read().strip().removeprefix("0x"))
    m = bytes.fromhex(open(f"{tmp}/{name}.hex").read().strip())
    if len(t) != len(m):
        sys.exit(f"FAIL: {name}: {len(m)} bytes on mainnet, {len(t)} on testnet: the proofs do not carry over")
    trailer = len(t) - 2 - int.from_bytes(t[-2:], "big")
    covered = set()
    for v in imms:
        vb = bytes.fromhex(v)
        k, seen = t.find(vb), set()
        while k >= 0:
            w = m[k:k + 20].hex()
            seen.add(w)
            covered.update(range(k, k + 20))
            k = t.find(vb, k + 1)
        if len(seen) != 1:
            sys.exit(f"FAIL: {name}: the immutable at the testnet value {v} reads {sorted(seen)} on mainnet")
        w = seen.pop()
        if values.get(v, w) != w:
            sys.exit(f"FAIL: the testnet value {v} maps to {values[v]} and {w}")
        values[v] = w
    stray = [i for i in range(trailer) if t[i] != m[i] and i not in covered]
    if stray:
        sys.exit(f"FAIL: {name}: the mainnet bytes differ outside the immutables at {hex(stray[0])} "
                 f"({len(stray)} bytes): the proofs do not carry over")
    open(f"{setdir}/onchain/{name}-runtime.hex", "w").write(m.hex())
    rows.append((name, addrs[name], len(m), hashlib.sha256(m).hexdigest()))
    print(f"{name}: {len(m)} bytes, the testnet code with its immutables"
          + (", CBOR trailer differs" if t[trailer:] != m[trailer:] else ""))
for v, w in values.items():
    print(f"  immutable {v} on testnet is {w} on mainnet")
json.dump({"values": [[v, w] for v, w in values.items() if v != w], "rows": rows, "block": block},
          open(f"{tmp}/map.json", "w"), indent=1)
PY

# The lifter's inputs, registry rows and certificates, in the patched tree.
python3 -I - "$SRC" "$tmp" <<'PY'
import json, hashlib, sys
src, tmp = sys.argv[1], sys.argv[2]
mp = json.load(open(f"{tmp}/map.json"))
ids = {"gate": "brainchain-370-gate", "board": "brainchain-370-board",
       "executor": "brainchain-370-executor", "log": "brainchain-log"}
cname = {"gate": "GuardianGate", "board": "TaskBoard", "executor": "DecisionExecutor", "log": "DecisionLog"}
reg_path = f"{src}/scripts/lift/certificates.json"
reg = json.load(open(reg_path))
for name, addr, size, digest in mp["rows"]:
    raw = open(f"{tmp}/{name}.hex").read().strip()
    row = next(r for r in reg["certificates"] if r["id"] == ids[name])
    open(f"{src}/{row['input']['hex']}", "w").write(raw)
    row["input"].update(file_sha256=hashlib.sha256(raw.encode()).hexdigest(), runtime_sha256=digest,
                        runtime_bytes=size,
                        provenance=f"BrainChain mainnet (chain id 274663) deployed runtime of {cname[name]} at {addr}, "
                                   f"contract set 3.7.0; eth_getCode at block {mp['block']} from https://rpc.usebrainchain.com. "
                                   f"{size} bytes, the immutables filled in.")
json.dump(reg, open(reg_path, "w"), indent=2)
open(reg_path, "a").write("\n")
PY
for id in brainchain-370-gate brainchain-370-board brainchain-370-executor brainchain-log; do
  (cd "$SRC" && python3 scripts/lift/lift.py --registry scripts/lift/certificates.json --write --only "$id" >/dev/null) ||
    fail "lift.py could not certify $id"
done

# The immutables in the proofs and the pins, as deployed.
python3 -I - "$SRC" "$SETDIR" "$tmp" <<'PY'
import json, re, sys, pathlib
src, setdir, tmp = sys.argv[1], sys.argv[2], sys.argv[3]
values = json.load(open(f"{tmp}/map.json"))["values"]
generated = re.compile(r"/(Cert|Check|CheckTries|CheckPart\d|Jumps|Ann|Check\d)\.lean$")
files = [p for p in pathlib.Path(src, "Blanc/Lift/BrainChain/V370").rglob("*.lean") if not generated.search(str(p))]
files.append(pathlib.Path(setdir, "lean/Claims.lean"))
files += sorted(pathlib.Path(setdir, "kits").glob("*/Challenge.lean"))
total = {}
for p in files:
    s = p.read_text()
    for old, new in values:
        n = len(re.findall("0x" + old, s, re.I))
        s = re.sub("0x" + old, "0x" + new, s, flags=re.I)
        pat = re.compile(r",\s*".join("0x" + old[i:i + 2] for i in range(0, 40, 2)), re.I)
        def repl(m, new=new):
            seps = re.findall(r",\s*", m.group(0))
            bs = ["0x" + new[i:i + 2] for i in range(0, 40, 2)]
            return bs[0] + "".join(a + b for a, b in zip(seps, bs[1:]))
        n += len(pat.findall(s))
        s = pat.sub(repl, s)
        total[old] = total.get(old, 0) + n
    p.write_text(s)
mut = pathlib.Path(setdir, "controls/statement-mutants.py")
m = mut.read_text()
for old, new in values:
    total[old] += m.count(f'"{old}"')
    m = m.replace(f'"{old}"', f'"{new}"')
mut.write_text(m)
for old, new in values:
    print(f"  {old} -> {new}: {total[old]} places in the proofs, pins, kit statements and statement mutants")
PY

# The witnesses' worlds. Where a run calls another contract, the callee must sit at the address the caller's bytes
# hold, so those addresses move with the immutables: the board's staking, token and DecisionLog, the gate's executor
# and board. A contract's own address is in no contract's bytes and stays: values made from it (the task subjects,
# the verdict's EIP-712 domain and the witness key's signature over it) were made for the testnet address.
python3 -I - "$SRC" "$tmp" <<'PY'
import json, pathlib, re, sys
src, tmp = sys.argv[1], sys.argv[2]
values = dict(json.load(open(f"{tmp}/map.json"))["values"])
callees = {"World.lean": ["stakingAdr", "tokenAdr", "decisionsAdr"], "Gate.lean": ["executorAdr", "boardAdr"]}
for f, names in callees.items():
    p = pathlib.Path(src, "Blanc/Lift/BrainChain/Witness/V370", f)
    s = p.read_text()
    for name in names:
        m = re.search(rf"^def {name} : Adr := 0x([0-9a-fA-F]{{40}})$", s, re.M)
        if not m:
            sys.exit(f"FAIL: Witness/V370/{f} defines no {name}")
        old = m.group(1).lower()
        if old not in values:
            sys.exit(f"FAIL: Witness/V370/{f} {name} {old} is not a testnet immutable that moved")
        s = s[:m.start(1)] + values[old] + s[m.end(1):]
        print(f"  witness {name} ({f}): {old} -> {values[old]}")
    p.write_text(s)
PY

# One patch on top of PROOF_HEAD; committing as its author at its date rebuilds it hash for hash.
date=$(date -u +%Y-%m-%dT%H:%M:00Z)
git -C "$SRC" add -A scripts/lift Blanc/Lift/BrainChain/V370 Blanc/Lift/BrainChain/Log Blanc/Lift/BrainChain/LogWs \
  Blanc/Lift/BrainChain/Witness/V370
GIT_AUTHOR_NAME=brainchaindev GIT_AUTHOR_EMAIL=hello@usebrainchain.com GIT_AUTHOR_DATE=$date \
GIT_COMMITTER_NAME=brainchaindev GIT_COMMITTER_EMAIL=hello@usebrainchain.com GIT_COMMITTER_DATE=$date \
  git -C "$SRC" commit -q -m "lift: contract set 3.7.0 on mainnet, its deployed runtimes and immutables"
n=$(( $(ls "$ROOT"/lean/patches/*.patch | wc -l) + 1 ))
git -C "$SRC" format-patch -q --start-number "$n" -o "$ROOT/lean/patches" HEAD~1..HEAD
new_head=$(git -C "$SRC" rev-parse HEAD)
sed -i.bak "s/^PROOF_HEAD=.*/PROOF_HEAD=$new_head/" "$ROOT/check.sh" && rm -f "$ROOT/check.sh.bak"

# The set's chain, addresses, sizes and hashes.
python3 -I - "$SETDIR" "$tmp" <<'PY'
import json, re, sys
setdir, tmp = sys.argv[1], sys.argv[2]
rows = json.load(open(f"{tmp}/map.json"))["rows"]
p = f"{setdir}/set.sh"
s = open(p).read()
s = s.replace("CHAIN_ID=0x430c6", "CHAIN_ID=0x430e7").replace("CHAIN_DEC=274630", "CHAIN_DEC=274663")
s = s.replace("https://rpc.testnet.usebrainchain.com", "https://rpc.usebrainchain.com")
body = "\n".join(f'  "{n} {a} {z} {d}"' for n, a, z, d in rows)
s = re.sub(r"CONTRACTS=\(\n.*?\n\)", "CONTRACTS=(\n" + body + "\n)", s, flags=re.S)
open(p, "w").write(s)
PY

echo "patch $(basename "$(ls "$ROOT"/lean/patches/*.patch | tail -1)"), PROOF_HEAD $new_head"
echo "next: SET=3.7.0 WORK=<a fresh directory> ./check.sh, then set-3.7.0/README.md, \"Mainnet\""
