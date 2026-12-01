#!/usr/bin/env bash
# Reads who holds each seat the theorems name, on BrainChain mainnet (chain 274663), at the latest
# block: the gate's watcher, the board's guardian, paused flag and owner, the executor's guardian
# and timelock, and the DecisionLog's owner, the executor's admin. Read-only: eth_chainId,
# eth_blockNumber, eth_getStorageAt and eth_call. Needs curl.
set -euo pipefail
RPC_URL=${RPC_URL:-https://rpc.usebrainchain.com}
GATE=0x3e5e23a5fF6548958ab3dDf42c51A59713cE550C
BOARD=0xf72857aABB25Fe1393b57d2356A090A7000ED13e
EXECUTOR=0x0eDd6c7dC362BC8ee4601A09d72eB7c651FcD88f
DECISIONS=0x53e0137e45C8bAc1018802aD36060cDda3B159F0

rpc() {
  curl -sS --fail --retry 3 -X POST -H 'Content-Type: application/json' \
    --data "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"$1\",\"params\":$2}" "$RPC_URL" |
    sed -n 's/.*"result":"\(0x[0-9a-fA-F]*\)".*/\1/p' | tr 'A-F' 'a-f'
}
word() { rpc eth_getStorageAt "[\"$1\",\"$2\",\"latest\"]"; }
address() { local w=${1#0x}; printf '0x%s\n' "${w: -40}"; }

[[ $(rpc eth_chainId '[]') == 0x430e7 ]] || { echo "$RPC_URL is not chain 274663" >&2; exit 1; }
echo "block $(( $(rpc eth_blockNumber '[]') ))"
echo "gate watcher (slot 0):         $(address "$(word $GATE 0x0)")"
slot5=$(word $BOARD 0x5)
echo "board guardian (slot 5):       $(address "$slot5")"
echo "board paused (slot 5, byte 20): $(( 16#${slot5: -42:2} ))"
echo "board owner (slot 4):          $(address "$(word $BOARD 0x4)")"
slot3=$(word $EXECUTOR 0x3)
echo "executor guardian (slot 3):    $(address "$slot3")"
echo "executor timelock (slot 3):    $(( 16#${slot3: -60:16} )) s"
admin=$(rpc eth_call '[{"to":"'"$DECISIONS"'","data":"0x8da5cb5b"},"latest"]')
echo "executor admin (DecisionLog owner()): $(address "$admin")"
SAFE=0xdFeFbdBF680568e8DC44abbbd657c0701964cC8c
PROPOSER=b09aa5aeb3702cfd50b6b62bc4532604938f21248a27a1d5ca736082b6819cc1
call() { rpc eth_call '[{"to":"'"$1"'","data":"'"$2"'"},"latest"]'; }
timelock=$(address "$admin")
proposes=$(call "$timelock" "0x91d14854${PROPOSER}000000000000000000000000${SAFE#0x}")
delay=$(call "$timelock" 0xf27a0c92)
echo "the Safe proposes on the admin timelock: $(( 16#${proposes#0x} )); minimum delay $(( 16#${delay#0x} )) s"
