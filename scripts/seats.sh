#!/usr/bin/env bash
# Reads who holds each seat the theorems name, on BrainChain mainnet (chain 274663), at the latest
# block: the gate's watcher, the board's guardian, paused flag and owner, and the executor's
# guardian. Read-only: eth_chainId, eth_blockNumber and eth_getStorageAt. Needs curl.
set -euo pipefail
RPC_URL=${RPC_URL:-https://rpc.usebrainchain.com}
GATE=0x3e5e23a5fF6548958ab3dDf42c51A59713cE550C
BOARD=0xf72857aABB25Fe1393b57d2356A090A7000ED13e
EXECUTOR=0x0eDd6c7dC362BC8ee4601A09d72eB7c651FcD88f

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
echo "executor guardian (slot 3):    $(address "$(word $EXECUTOR 0x3)")"
