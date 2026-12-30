#!/usr/bin/env bash
# Rebuilds the Lean proofs about BrainChain's GuardianGate, TaskBoard and DecisionExecutor from
# pinned sources and checks them. SET picks the contract set: 3.6.0 (the default, on mainnet), or
# 3.7.0 (its four contracts on the chain set-3.7.0/set.sh names, with the DecisionLog).
#
# Needs git and curl, plus perl, xxd or python3 to turn hex into bytes. Everything else (elan, the
# Lean toolchain, Blanc, Jaune, the Mathlib cache) is fetched into $WORK (default ./work) and
# $ELAN_HOME (default ~/.elan). The only calls to BrainChain are reads: eth_chainId and
# eth_getCode.
#
# Environment: SET, WORK, ELAN_HOME, RPC_URL, REPLAY_JOBS (default 4), SKIP_REPLAY=1.
set -euo pipefail

BLANC_URL=https://github.com/skbaek/blanc.git
BLANC_BASE=bdb298483ac6cf82e70732df378aa8b443f7ec1c
PROOF_HEAD=679d6235b2cd354f2fa5a0433c3aa8b486cb636a
CHAIN_ID=0x430e7
CHAIN_DEC=274663
USER_RPC_URL=${RPC_URL:-}
RPC_URL=${RPC_URL:-https://rpc.usebrainchain.com}
SET=${SET:-3.6.0}
ELAN_INIT=https://raw.githubusercontent.com/leanprover/elan/v4.4.0/elan-init.sh

# name, address, runtime size, runtime sha256
CONTRACTS=(
  "gate 0x3e5e23a5fF6548958ab3dDf42c51A59713cE550C 1480 3afb4a48cdac97d7ab4d728c09f1c20c107279c7e73c523db29b98dec9d7aac1"
  "board 0xf72857aABB25Fe1393b57d2356A090A7000ED13e 17313 f6b5c6254c9462c1f08fba8cc04eabcdb742d84eea66709d56d14fefc321b7ea"
  "executor 0x0eDd6c7dC362BC8ee4601A09d72eB7c651FcD88f 10011 1eaf452b420dabde6aef8e313153336b61e1ba9126ece3e8473547c0885ba06f"
)

ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
# Where the set's statements, axioms list and deployed bytes live; modules of other sets are not replayed.
SETDIR=$ROOT
OTHER_SETS='^Blanc/Lift/BrainChain/((V370|Log|LogWs|Witness/V370)/|ReachQuiet\.lean$)'
WORK=${WORK:-$ROOT/work}
SRC=$WORK/blanc
LOGS=$WORK/logs
export ELAN_HOME=${ELAN_HOME:-$HOME/.elan}
export PATH=$ELAN_HOME/bin:$PATH

MODULES=(
  Blanc.Lift.BrainChain.Gate.Cert Blanc.Lift.BrainChain.Gate.Check Blanc.Lift.BrainChain.Gate.Jumps
  Blanc.Lift.BrainChain.GateWs.Ann Blanc.Lift.BrainChain.GateWs.Check0 Blanc.Lift.BrainChain.GateWs.Check
  Blanc.Lift.BrainChain.Board.Cert Blanc.Lift.BrainChain.Board.CheckTries
  Blanc.Lift.BrainChain.Board.CheckPart0 Blanc.Lift.BrainChain.Board.CheckPart1
  Blanc.Lift.BrainChain.Board.CheckPart2 Blanc.Lift.BrainChain.Board.CheckPart3
  Blanc.Lift.BrainChain.Board.Check Blanc.Lift.BrainChain.Board.Jumps
  Blanc.Lift.BrainChain.BoardWs.Ann Blanc.Lift.BrainChain.BoardWs.Check0
  Blanc.Lift.BrainChain.BoardWs.Check1 Blanc.Lift.BrainChain.BoardWs.Check2
  Blanc.Lift.BrainChain.BoardWs.Check3 Blanc.Lift.BrainChain.BoardWs.Check
  Blanc.Lift.BrainChain.Walk
  Blanc.Lift.BrainChain.Gate.Guards Blanc.Lift.BrainChain.Gate.Writes
  Blanc.Lift.BrainChain.Board.Guards Blanc.Lift.BrainChain.Board.Writes
  Blanc.Lift.BrainChain.Executor.Cert Blanc.Lift.BrainChain.Executor.CheckTries
  Blanc.Lift.BrainChain.Executor.CheckPart0 Blanc.Lift.BrainChain.Executor.CheckPart1
  Blanc.Lift.BrainChain.Executor.CheckPart2 Blanc.Lift.BrainChain.Executor.CheckPart3
  Blanc.Lift.BrainChain.Executor.Check Blanc.Lift.BrainChain.Executor.Jumps
  Blanc.Lift.BrainChain.Query
  Blanc.Lift.BrainChain.Executor.Guards Blanc.Lift.BrainChain.Executor.Execute
  Blanc.Lift.BrainChain.ReachKit Blanc.Lift.BrainChain.Executor.Marks
  Blanc.Lift.BrainChain.Board.Transfer Blanc.Lift.BrainChain.Board.Settle
  Blanc.Lift.BrainChain.Board.Finalize
  Blanc.Lift.BrainChain.Board.Pay Blanc.Lift.BrainChain.Board.PaySettle
  Blanc.Lift.BrainChain.Board.FinalizePay Blanc.Lift.BrainChain.Board.FinalizeRuled
  Blanc.Lift.BrainChain.Board.Bond Blanc.Lift.BrainChain.Board.FinalizeAppealed
  Blanc.Lift.BrainChain.Board.FinalizeSettled Blanc.Lift.BrainChain.Board.FinalizeAll
  Blanc.Lift.BrainChain.Board.Ruling Blanc.Lift.BrainChain.Board.RuleWalk
  Blanc.Lift.BrainChain.Board.RulePays Blanc.Lift.BrainChain.Board.AppealWalk
  Blanc.Lift.BrainChain.Board.AppealPays
  Blanc.Lift.BrainChain.Board.MemFacts Blanc.Lift.BrainChain.Board.MemStore
  Blanc.Lift.BrainChain.Board.RecordDecode Blanc.Lift.BrainChain.Board.MemLemmas
  Blanc.Lift.BrainChain.Board.TailLog Blanc.Lift.BrainChain.Board.RulingLog
  Blanc.Lift.BrainChain.Board.RulePaysLog Blanc.Lift.BrainChain.Board.AppealLog
  Blanc.Lift.RunReplies Blanc.Lift.RunRepliesRefute Blanc.Lift.BrainChain.Board.Premises
  Blanc.Lift.BrainChain.Witness.Kit Blanc.Lift.BrainChain.Witness.Lifted
  Blanc.Lift.BrainChain.Witness.World Blanc.Lift.BrainChain.Witness.Static
  Blanc.Lift.BrainChain.Witness.BoardWorld
  Blanc.Lift.BrainChain.Witness.BoardFinalize Blanc.Lift.BrainChain.Witness.BoardRule
  Blanc.Lift.BrainChain.Witness.BoardGuards Blanc.Lift.BrainChain.Witness.Lemmas
  Blanc.Lift.BrainChain.Witness.Gate Blanc.Lift.BrainChain.Witness.Executor
)

case $SET in
  3.6.0) ;;
  3.7.0) SETDIR=$ROOT/set-3.7.0
    # shellcheck source=set-3.7.0/set.sh
    source "$SETDIR/set.sh" ;;
  *) printf 'FAIL: unknown SET %s (3.6.0 or 3.7.0)\n' "$SET" >&2; exit 1 ;;
esac

START=$SECONDS
fail() { printf '\nFAIL: %s\n' "$*" >&2; exit 1; }
section() { printf '\n== %s\n' "$1"; T0=$SECONDS; }
took() { printf -- '-- %ds\n' $((SECONDS - T0)); }
in_src() { (cd "$SRC" && "$@"); }

sha256() {
  if command -v sha256sum >/dev/null; then sha256sum | cut -d' ' -f1; else shasum -a 256 | cut -d' ' -f1; fi
}

unhex() {
  if command -v perl >/dev/null; then perl -ne 'chomp; print pack("H*", $_)'
  elif command -v xxd >/dev/null; then xxd -r -p
  else python3 -c 'import sys; sys.stdout.buffer.write(bytes.fromhex(sys.stdin.read().strip()))'
  fi
}

rpc() {
  curl -sS --fail --retry 3 -X POST -H 'Content-Type: application/json' \
    --data "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"$1\",\"params\":$2}" "$RPC_URL" |
    sed -n 's/.*"result":"\(0x[0-9a-fA-F]*\)".*/\1/p' | tr 'A-F' 'a-f'
}

section "host"
for tool in git curl tar; do command -v "$tool" >/dev/null || fail "$tool is required"; done
command -v perl >/dev/null || command -v xxd >/dev/null || command -v python3 >/dev/null ||
  fail "perl, xxd or python3 is required to turn hex into bytes"
mkdir -p "$WORK" "$LOGS"
cores=$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo '?')
mem_gb=$(awk '/^MemTotal/ {printf "%d", $2 / 1048576}' /proc/meminfo 2>/dev/null || echo '?')
disk_gb=$(df -Pk "$WORK" | awk 'NR == 2 {printf "%d", $4 / 1048576}')
echo "cores $cores, memory ${mem_gb} GB, free disk ${disk_gb} GB under $WORK"
[[ $mem_gb == '?' || $mem_gb -ge 12 ]] || echo "warning: the check can need about 8 GB of memory"
[[ $disk_gb -ge 13 ]] || echo "warning: the check needs about 8 GB under $WORK, plus 3.5 GB for the toolchain and downloads"

section "sources: Blanc $BLANC_BASE plus lean/patches"
if [[ -d $SRC/.git ]] && [[ $(git -C "$SRC" rev-parse HEAD 2>/dev/null) == "$PROOF_HEAD" ]]; then
  echo "reusing $SRC"
else
  rm -rf "$SRC"
  git init -q "$SRC"
  git -C "$SRC" fetch -q --depth 1 "$BLANC_URL" "$BLANC_BASE"
  git -C "$SRC" checkout -q --detach FETCH_HEAD
  [[ $(git -C "$SRC" rev-parse HEAD) == "$BLANC_BASE" ]] || fail "fetched Blanc is not at $BLANC_BASE"
  patches=("$ROOT"/lean/patches/*.patch)
  # Committing as the patches' author, at their dates, rebuilds the original commits hash for hash.
  author=$(sed -n '2s/^From: //p' "${patches[0]}")
  GIT_COMMITTER_NAME=${author% <*} GIT_COMMITTER_EMAIL=$(sed 's/.*<\(.*\)>$/\1/' <<<"$author") \
    git -C "$SRC" -c user.name=check -c user.email=check@localhost \
    am -q --committer-date-is-author-date "${patches[@]}"
fi
head=$(git -C "$SRC" rev-parse HEAD)
[[ $head == "$PROOF_HEAD" ]] || fail "the patches produced $head, expected $PROOF_HEAD"
git -C "$SRC" diff --quiet HEAD || fail "$SRC has local changes; remove it to start over"
git -C "$SRC" diff --quiet "$BLANC_BASE" HEAD -- lean-toolchain lakefile.lean lake-manifest.json ||
  fail "the patches change Blanc's toolchain or dependency pins"
git -C "$SRC" log --format='%h %s' "$BLANC_BASE..HEAD"
echo "HEAD $head; toolchain $(cat "$SRC/lean-toolchain"), dependency pins unchanged from Blanc"
took

section "lean toolchain"
if ! command -v elan >/dev/null; then
  echo "installing elan into $ELAN_HOME"
  curl -sSfL "$ELAN_INIT" | sh -s -- -y --default-toolchain none --no-modify-path
fi
elan --version
in_src lean --version
took

section "mathlib cache"
in_src lake exe cache get > "$LOGS/cache.log" 2>&1 || { tail -20 "$LOGS/cache.log"; fail "lake exe cache get"; }
tail -2 "$LOGS/cache.log"
took

section "build the BrainChain modules (log: $LOGS/build.log)"
in_src lake build "${MODULES[@]}" > "$LOGS/build.log" 2>&1 || { tail -40 "$LOGS/build.log"; fail "lake build"; }
tail -1 "$LOGS/build.log"
took

section "trust surface: no sorry, admit, native_decide, implemented_by, extern, axiom, opaque or unsafe"
changed=()
while IFS= read -r f; do changed+=("$f"); done < <(git -C "$SRC" diff --name-only "$BLANC_BASE" HEAD -- 'Blanc/*.lean')
[[ ${#changed[@]} -gt 0 ]] || fail "no changed modules found"
pattern='sorry|admit|native_decide|implemented_by|extern|axiom|opaque|unsafe'
hits=$(in_src grep -n -w -E "$pattern" "${changed[@]}" "$SETDIR/lean/Claims.lean" "$SETDIR/lean/CodeHex.lean" || true)
[[ -z $hits ]] || fail "forbidden tokens:"$'\n'"$hits"
echo "${#changed[@]} Lean modules added by the patches, plus the set's Claims.lean: clean"
took

section "the certified bytes are the deployed contracts"
printed=$(in_src lake env lean "$SETDIR/lean/CodeHex.lean") || fail "$SETDIR/lean/CodeHex.lean"
chain=$(rpc eth_chainId '[]') || fail "no answer from $RPC_URL"
[[ $chain == "$CHAIN_ID" ]] || fail "$RPC_URL reports chain ${chain:-nothing}, expected $CHAIN_ID ($CHAIN_DEC)"
for row in "${CONTRACTS[@]}"; do
  read -r name address size digest <<<"$row"
  hex=$(awk -v n="$name" '$1 == n {print $2}' <<<"$printed")
  [[ $hex =~ ^0x[0-9a-f]+$ ]] || fail "lean/CodeHex.lean printed no bytes for $name"
  got_size=$(( (${#hex} - 2) / 2 ))
  got_sha=$(printf '%s' "${hex#0x}" | unhex | sha256)
  echo "$name: certified bytes $got_size, sha256 $got_sha"
  [[ $got_size == "$size" && $got_sha == "$digest" ]] || fail "expected $size bytes, sha256 $digest"
  repo_hex=$(tr -d ' \n' < "$SETDIR/onchain/$name-runtime.hex" | tr 'A-F' 'a-f')
  [[ ${repo_hex#0x} == "${hex#0x}" ]] || fail "onchain/$name-runtime.hex differs from the certified bytes"
  deployed=$(rpc eth_getCode "[\"$address\",\"latest\"]") || fail "eth_getCode failed"
  [[ -n $deployed ]] || fail "eth_getCode returned nothing for $address"
  [[ $deployed == "$hex" ]] || fail "the code at $address on chain $CHAIN_DEC differs from the certified bytes"
  echo "$name: eth_getCode($address) on chain $CHAIN_DEC is identical"
done
took

section "exact statements (${SETDIR#$ROOT/}/lean/Claims.lean)"
in_src lake env lean -DwarningAsError=true "$SETDIR/lean/Claims.lean" || fail "a pinned statement no longer matches"
echo "$(grep -c '^-- BrainChain:' "$SETDIR/lean/Claims.lean") pinned statements match the theorems"
took

section "axioms (${SETDIR#$ROOT/}/lean/Axioms.lean)"
axioms=$(in_src lake env lean -DwarningAsError=true "$SETDIR/lean/Axioms.lean") || fail "$SETDIR/lean/Axioms.lean"
printf '%s\n' "$axioms"
expected=$(grep -c '^#print axioms' "$SETDIR/lean/Axioms.lean")
flat=$(tr '\n' ' ' <<<"$axioms")
lists=$(grep -o 'depends on axioms: \[[^]]*\]' <<<"$flat" || true)
none=$( (grep -o 'does not depend on any axioms' <<<"$flat" || true) | wc -l | tr -d ' ')
reported=$(( $(grep -c . <<<"$lists" || true) + none ))
[[ $reported == "$expected" ]] || fail "expected $expected axiom reports, read $reported"
extra=$(sed 's/.*\[\(.*\)\]/\1/' <<<"$lists" | tr ',' '\n' | tr -d ' ' | grep -v -x -E 'propext|Classical\.choice|Quot\.sound' | sort -u || true)
[[ -z $extra ]] || fail "axioms beyond propext, Classical.choice and Quot.sound: $(tr '\n' ' ' <<<"$extra")"
echo "$expected theorems, none beyond propext, Classical.choice and Quot.sound"
took

if [[ ${SKIP_REPLAY:-0} != 1 ]]; then
  replay=()
  for f in "${changed[@]}"; do [[ $f =~ $OTHER_SETS ]] || replay+=("$f"); done
  section "kernel replay with leanchecker (${#replay[@]} modules, ${REPLAY_JOBS:-4} at a time)"
  results=$(for f in "${replay[@]}"; do m=${f%.lean}; echo "${m//\//.}"; done |
    xargs -P "${REPLAY_JOBS:-4}" -I{} sh -c \
      'cd "$1" && lake env leanchecker "$2" > "$3/replay-$2.log" 2>&1 && echo "ok   $2" || echo "FAIL $2"' \
      _ "$SRC" {} "$LOGS" | sort -k2)
  printf '%s\n' "$results"
  ! grep -q '^FAIL' <<<"$results" || fail "kernel replay (logs: $LOGS/replay-*.log)"
  took
fi

total=$((SECONDS - START))
printf '\nPASS: contract set %s, %d theorems about BrainChain contracts on chain %s, on bytes identical to the chain, in %d min %d s\n' \
  "$SET" "$expected" "$CHAIN_DEC" $((total / 60)) $((total % 60))
