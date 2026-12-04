#!/usr/bin/env bash
# Reads the storage the DecisionLog theorems name, on BrainChain testnet (chain 274630), for the
# DecisionLog of contract set 3.7.0: the owner (slot 0), the brain (slot 2), the attestation
# verifier (slot 6) and the packed attestedAt and maxAttestationAge (slot 12), at the latest block
# and at block 7981, the block that deployed it. Read-only: eth_chainId, eth_blockNumber and
# eth_getStorageAt. Needs curl.
set -euo pipefail
RPC_URL=${TESTNET_RPC_URL:-https://rpc.testnet.usebrainchain.com}
LOG=0x38143da17afAE4C994427744315348c904913B86
DEPLOYED_AT=7981

rpc() {
  curl -sS --fail --retry 3 -X POST -H 'Content-Type: application/json' \
    --data "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"$1\",\"params\":$2}" "$RPC_URL" |
    sed -n 's/.*"result":"\(0x[0-9a-fA-F]*\)".*/\1/p' | tr 'A-F' 'a-f'
}
word() { rpc eth_getStorageAt "[\"$LOG\",\"$1\",\"$2\"]"; }
address() { local w=${1#0x}; printf '0x%s\n' "${w: -40}"; }
packed() {
  local w=${1#0x}
  echo "attestedAt $(( 16#${w: -16} )), maxAttestationAge $(( 16#${w: -32:16} )) s"
}

[[ $(rpc eth_chainId '[]') == 0x430c6 ]] || { echo "$RPC_URL is not chain 274630" >&2; exit 1; }
latest=$(( $(rpc eth_blockNumber '[]') ))
echo "block $latest"
echo "owner (slot 0):                $(address "$(word 0x0 latest)")"
echo "brain (slot 2):                $(address "$(word 0x2 latest)")"
echo "attestation verifier (slot 6): $(address "$(word 0x6 latest)")"
echo "slot 12:                       $(packed "$(word 0xc latest)")"
at=$(printf '0x%x' "$DEPLOYED_AT")
echo "block $DEPLOYED_AT (deployment), slot 12: $(packed "$(word 0xc "$at")")"
