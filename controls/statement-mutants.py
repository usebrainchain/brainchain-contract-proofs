#!/usr/bin/env python3
"""Statement mutants: each copy of a proof module changes one thing a theorem states, keeps the
proofs, and must fail to elaborate. Run from the patched Blanc tree (work/blanc after ./check.sh):

    python3 -I <repo>/controls/statement-mutants.py

An optional first and last mutant number (1-based, inclusive) runs a slice.

Exits 0 when every mutant is rejected, 1 when one elaborates.
"""
import pathlib
import subprocess
import sys
import tempfile

BASE = "Blanc/Lift/BrainChain"

MUTANTS = [
    ("safe address moved by one", "Gate/Guards.lean",
     "def safe : Adr := 0xdfefbdbf680568e8dc44abbbd657c0701964cc8c",
     "def safe : Adr := 0xdfefbdbf680568e8dc44abbbd657c0701964cc8d"),
    ("watcher read from slot 1", "Gate/Guards.lean",
     "(b.getStorVal sevm.currentTarget 0).toAdr", "(b.getStorVal sevm.currentTarget 1).toAdr"),
    ("setPaused selector swapped for veto's", "Gate/Guards.lean",
     "def setPausedSelector : B256 := 0x5b95e0a6", "def setPausedSelector : B256 := 0xb9180682"),
    ("watcher may unpause", "Gate/Guards.lean",
     "(Sevm.argWord F.sevm 0 ≠ 0 ∧ F.sevm.caller = watcherIn F.sevm F.devm) := by\n  have neutral",
     "(Sevm.argWord F.sevm 0 = 0 ∧ F.sevm.caller = watcherIn F.sevm F.devm) := by\n  have neutral"),
    ("veto by the Safe only", "Gate/Guards.lean",
     "    F.sevm.caller = safe ∨ F.sevm.caller = watcherIn F.sevm F.devm := by",
     "    F.sevm.caller = safe := by"),
    ("watcher set by the watcher", "Gate/Guards.lean",
     "    (selector : Sevm.selector F.sevm = setWatcherSelector)\n    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :\n    F.sevm.caller = safe := by",
     "    (selector : Sevm.selector F.sevm = setWatcherSelector)\n    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :\n    F.sevm.caller = watcherIn F.sevm F.devm := by"),
    ("gate writes slot 1", "Gate/Writes.lean",
     "    write.key = 0 ∧ Sevm.selector", "    write.key = 1 ∧ Sevm.selector"),
    ("board owner read from slot 3", "Board/Guards.lean",
     "(b.getStorVal sevm.currentTarget 4).toAdr", "(b.getStorVal sevm.currentTarget 3).toAdr"),
    ("board guardian read from slot 6", "Board/Guards.lean",
     "(b.getStorVal sevm.currentTarget 5).toAdr", "(b.getStorVal sevm.currentTarget 6).toAdr"),
    ("guardian replaced by the guardian", "Board/Guards.lean",
     "    (selector : Sevm.selector F.sevm = setGuardianSelector)\n    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :\n    F.sevm.caller = ownerIn F.sevm F.devm := by",
     "    (selector : Sevm.selector F.sevm = setGuardianSelector)\n    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :\n    F.sevm.caller = guardianIn F.sevm F.devm := by"),
    ("board pause by the guardian only", "Board/Guards.lean",
     "    F.sevm.caller = guardianIn F.sevm F.devm ∨ F.sevm.caller = ownerIn F.sevm F.devm := by\n  have neutral",
     "    F.sevm.caller = guardianIn F.sevm F.devm := by\n  have neutral"),
    ("paused word written by setGuardian is left out", "Board/Writes.lean",
     "    Sevm.selector root.sevm = setPausedSelector ∨ Sevm.selector root.sevm = setGuardianSelector ∨\n      Sevm.selector root.sevm = postSelector ∨ HashSlot root.sevm 5 := by",
     "    Sevm.selector root.sevm = setPausedSelector ∨\n      Sevm.selector root.sevm = postSelector ∨ HashSlot root.sevm 5 := by"),
    ("executor's DecisionLog moved by one", "Executor/Guards.lean",
     "def decisions : Adr := 0x53e0137e45c8bac1018802ad36060cdda3b159f0",
     "def decisions : Adr := 0x53e0137e45c8bac1018802ad36060cdda3b159f1"),
    ("owner() selector changed", "Executor/Guards.lean",
     "def ownerData : Bytes := [0x8d, 0xa5, 0xcb, 0x5b]", "def ownerData : Bytes := [0x8d, 0xa5, 0xcb, 0x5c]"),
    ("executor guardian read from slot 4", "Executor/Guards.lean",
     "(b.getStorVal sevm.currentTarget 3).toAdr", "(b.getStorVal sevm.currentTarget 4).toAdr"),
    ("changes read from mapping slot 8", "Executor/Execute.lean",
     "def changeSlot (id : B256) : B256 := mapSlot id 7", "def changeSlot (id : B256) : B256 := mapSlot id 8"),
    ("executed read from byte 10", "Executor/Execute.lean",
     "def executedOf (w : B256) : B256 := 0xff &&& (w / 0x10000000000000000)",
     "def executedOf (w : B256) : B256 := 0xff &&& (w / 0x100000000000000000000)"),
    ("grace period one second shorter", "Executor/Execute.lean",
     "(etaOf (flagsWord F.sevm F.devm (Sevm.argWord F.sevm 0))).toNat + 1209600 := by",
     "(etaOf (flagsWord F.sevm F.devm (Sevm.argWord F.sevm 0))).toNat + 1209599 := by"),
    ("executed marked in byte 9", "Executor/Marks.lean",
     "def markExecuted (w : B256) : B256 := 0x10000000000000000 ||| (~~~0xff0000000000000000 &&& w)",
     "def markExecuted (w : B256) : B256 := 0x1000000000000000000 ||| (~~~0xff000000000000000000 &&& w)"),
    ("the external instruction is a STATICCALL", "Executor/Marks.lean",
     "    x = .call ∧\n      N.devm.getStorVal", "    x = .staticcall ∧\n      N.devm.getStorVal"),
    ("transfer selector one off", "Board/Transfer.lean",
     "  [0xa9, 0x05, 0x9c, 0xbb] ++ dst.toBytes ++ value.toBytes",
     "  [0xa9, 0x05, 0x9c, 0xbc] ++ dst.toBytes ++ value.toBytes"),
    ("transfer sends ether", "Board/Transfer.lean",
     "d.stack = g :: tok :: 0 :: i :: n :: o :: m :: S", "d.stack = g :: tok :: 1 :: i :: n :: o :: m :: S"),
    ("transfer pays the caller's own recipient word", "Board/Transfer.lean",
     "TransferAt T.d (addrMask &&& (kw &&& addrMask)) (addrMask &&& tw) v := by",
     "TransferAt T.d (addrMask &&& (kw &&& addrMask)) (addrMask &&& kw) v := by"),
    ("transfer amount is the recipient word", "Board/Transfer.lean",
     "TransferAt T.d (addrMask &&& (kw &&& addrMask)) (addrMask &&& tw) v := by",
     "TransferAt T.d (addrMask &&& (kw &&& addrMask)) (addrMask &&& tw) tw := by"),
    ("transfer goes to the wrong token", "Board/Transfer.lean",
     "TransferAt T.d (addrMask &&& (kw &&& addrMask)) (addrMask &&& tw) v := by",
     "TransferAt T.d (addrMask &&& (tw &&& addrMask)) (addrMask &&& tw) v := by"),
    ("transfer window one byte short", "Board/Transfer.lean",
     "    (d.memory.read i.toNat n.toNat).1 = transferInput dst value",
     "    (d.memory.read i.toNat (n.toNat + 1)).1 = transferInput dst value"),
    ("refund amount read from word 2", "Board/Finalize.lean",
     "        (mask128 &&& R.devm.getStorVal R.sevm.currentTarget\n          (taskSlot (Sevm.argWord R.sevm 0) + 1)) := by",
     "        (mask128 &&& R.devm.getStorVal R.sevm.currentTarget\n          (taskSlot (Sevm.argWord R.sevm 0) + 2)) := by"),
    ("refund recipient read from word 1", "Board/Finalize.lean",
     "(addrMask &&& N.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0)))",
     "(addrMask &&& N.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1))"),
    ("status 4 allowed", "Board/Finalize.lean",
     "(taskSlot (Sevm.argWord R.sevm 0) + 1)) = 3)", "(taskSlot (Sevm.argWord R.sevm 0) + 1)) = 4)"),
    ("transfer to another token", "Board/Finalize.lean",
     "      TransferAt N.devm tokenWord\n", "      TransferAt N.devm (tokenWord + 1)\n"),
    ("no release call", "Board/Finalize.lean",
     "    x = .call → ReleaseCall N.devm ∨\n", "    x = .call → False ∨\n"),
    ("task record at mapping slot 11", "Board/Finalize.lean",
     "def taskSlot (id : B256) : B256 := mapSlot id 10", "def taskSlot (id : B256) : B256 := mapSlot id 11"),
    ("status read from byte 23", "Board/Finalize.lean",
     "(w / 0x1000000000000000000000000000000000000000000000000)", "(w / 0x100000000000000000000000000000000000000000000000000)"),
    ("finalize selector changed", "Board/Finalize.lean",
     "def finalizeSelector : B256 := 0x05261aea", "def finalizeSelector : B256 := 0x05261aeb"),
    ("returned transfer: pointer bound 2^200", "Board/Pay.lean",
     "∧\n      96 ≤ q.toNat ∧ q.toNat ≤ p.toNat + 2 ^ 201 := by",
     "∧\n      96 ≤ q.toNat ∧ q.toNat ≤ p.toNat + 2 ^ 200 := by"),
    ("returned transfer: replies of 2^255 bytes allowed", "Board/Pay.lean",
     "    (hrep : ∀ {d d' : Devm}, P sevm d (.exec .call) d' → d'.returnData.length < 2 ^ 200)\n    (reads",
     "    (hrep : ∀ {d d' : Devm}, P sevm d (.exec .call) d' → d'.returnData.length < 2 ^ 255)\n    (reads"),
    ("fee in ten thousand and one parts", "Board/PaySettle.lean",
     "(bounty &&& mask128) / Bytes.toB256 [39, 16]", "(bounty &&& mask128) / Bytes.toB256 [39, 17]"),
    ("payee read from slot 5", "Board/PaySettle.lean",
     "(base + Bytes.toB256 [6]))\n        (mask128 &&& ((mask128 &&& (mask128 &&& b.getStorVal",
     "(base + Bytes.toB256 [5]))\n        (mask128 &&& ((mask128 &&& (mask128 &&& b.getStorVal"),
    ("fee recipient read from slot 8", "Board/PaySettle.lean",
     "(base + Bytes.toB256 [7]))\n        (feeOf w (mask128 &&& b.getStorVal",
     "(base + Bytes.toB256 [8]))\n        (feeOf w (mask128 &&& b.getStorVal"),
    ("payee receives the bounty and the fee", "Board/PaySettle.lean",
     "          (mask128 &&& feeOf w (mask128 &&& b.getStorVal sevm.currentTarget (base + Bytes.toB256 [1]))))) := by",
     "          feeOf w (mask128 &&& b.getStorVal sevm.currentTarget (base + Bytes.toB256 [1])))) := by"),
    ("payment walk without its status premise", "Board/PaySettle.lean",
     "(hp : p.toNat < 2 ^ 160) (hpay : pay ≠ 0)\n    (run : Reach P cert.prog sevm ⟨St b (a0 :: pay",
     "(hp : p.toNat < 2 ^ 160)\n    (run : Reach P cert.prog sevm ⟨St b (a0 :: pay"),
    ("payment walk without the release call", "Board/PaySettle.lean",
     "    (∃ f, T.f = .next (.exec .call) f) → ReleaseCall T.d ∨ ∃ w : B256,",
     "    (∃ f, T.f = .next (.exec .call) f) → ∃ w : B256,"),
    ("accepted flag read from byte 24", "Board/FinalizePay.lean",
     "(Bytes.toB256 [1, 0]).bexp (Bytes.toB256 [25]))", "(Bytes.toB256 [1, 0]).bexp (Bytes.toB256 [24]))"),
    ("refund when the flag is set", "Board/FinalizePay.lean",
     "  (pay = 0 ∧ TransferAt d tokenWord (addrMask &&& d.getStorVal sevm.currentTarget base)",
     "  (pay ≠ 0 ∧ TransferAt d tokenWord (addrMask &&& d.getStorVal sevm.currentTarget base)"),
    ("payment without the flag", "Board/FinalizePay.lean",
     "  (pay ≠ 0 ∧ ∃ w : B256,\n    TransferAt d tokenWord (addrMask &&& d.getStorVal sevm.currentTarget (base + Bytes.toB256 [7]))",
     "  (∃ w : B256,\n    TransferAt d tokenWord (addrMask &&& d.getStorVal sevm.currentTarget (base + Bytes.toB256 [7]))"),
    ("graded walk run on a disputed task", "Board/FinalizePay.lean",
     "theorem finalize_pays_graded {R N : Exec.Deriv}\n    (pc : R.pc = 0) (onCode : R.sevm.code = code)\n    (stack : R.devm.stack = []) (memory : R.devm.memory = Mem.empty)\n    (selector : Sevm.selector R.sevm = finalizeSelector)\n    (fork : CoveredFork R.sevm.benvStat.fork)\n    (apart : taskSlot (Sevm.argWord R.sevm 0) + 1 ≠ 0)\n    (hstatus : statusOf (R.devm.getStorVal R.sevm.currentTarget\n        (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 4)",
     "theorem finalize_pays_graded {R N : Exec.Deriv}\n    (pc : R.pc = 0) (onCode : R.sevm.code = code)\n    (stack : R.devm.stack = []) (memory : R.devm.memory = Mem.empty)\n    (selector : Sevm.selector R.sevm = finalizeSelector)\n    (fork : CoveredFork R.sevm.benvStat.fork)\n    (apart : taskSlot (Sevm.argWord R.sevm 0) + 1 ≠ 0)\n    (hstatus : statusOf (R.devm.getStorVal R.sevm.currentTarget\n        (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 5)"),
    ("ruling flag read from byte 19", "Board/FinalizeRuled.lean",
     "Bytes.toB256 [255] &&& (w / Bytes.toB256 [1] <<< (Bytes.toB256 [144]).toNat)",
     "Bytes.toB256 [255] &&& (w / Bytes.toB256 [1] <<< (Bytes.toB256 [152]).toNat)"),
    ("ruled walk run on an appealed task", "Board/FinalizeRuled.lean",
     "    (hstatus : statusOf (R.devm.getStorVal R.sevm.currentTarget\n        (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 8)",
     "    (hstatus : statusOf (R.devm.getStorVal R.sevm.currentTarget\n        (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 9)"),
    ("ruling read from mapping slot 12", "Board/FinalizeRuled.lean",
     "(ruledOf (R.devm.getStorVal R.sevm.currentTarget (mapSlot (Sevm.argWord R.sevm 0) 11)))",
     "(ruledOf (R.devm.getStorVal R.sevm.currentTarget (mapSlot (Sevm.argWord R.sevm 0) 12)))"),
    ("ruled walk without its slot premise", "Board/FinalizeRuled.lean",
     "    (apart11 : mapSlot (Sevm.argWord R.sevm 0) 11 ≠ 0)\n", ""),
    ("bond recipient read from the third word", "Board/FinalizeAppealed.lean",
     "  TransferAt d tokenWord (addrMask &&& d.getStorVal sevm.currentTarget (a + Bytes.toB256 [1]))\n    (mask128 &&& d.getStorVal sevm.currentTarget (a + Bytes.toB256 [2])) ∨",
     "  TransferAt d tokenWord (addrMask &&& d.getStorVal sevm.currentTarget (a + Bytes.toB256 [2]))\n    (mask128 &&& d.getStorVal sevm.currentTarget (a + Bytes.toB256 [2])) ∨"),
    ("bond amount read from the second word", "Board/FinalizeAppealed.lean",
     "  TransferAt d tokenWord (addrMask &&& d.getStorVal sevm.currentTarget (a + Bytes.toB256 [1]))\n    (mask128 &&& d.getStorVal sevm.currentTarget (a + Bytes.toB256 [2])) ∨",
     "  TransferAt d tokenWord (addrMask &&& d.getStorVal sevm.currentTarget (a + Bytes.toB256 [1]))\n    (mask128 &&& d.getStorVal sevm.currentTarget (a + Bytes.toB256 [1])) ∨"),
    ("bond amount masked as an address", "Board/FinalizeAppealed.lean",
     "    (mask128 &&& d.getStorVal sevm.currentTarget (a + Bytes.toB256 [2])) ∨",
     "    (addrMask &&& d.getStorVal sevm.currentTarget (a + Bytes.toB256 [2])) ∨"),
    ("appealed outcome without the bond transfer", "Board/FinalizeAppealed.lean",
     "(base a : B256) : Prop :=\n  TransferAt d tokenWord (addrMask &&& d.getStorVal sevm.currentTarget (a + Bytes.toB256 [1]))\n    (mask128 &&& d.getStorVal sevm.currentTarget (a + Bytes.toB256 [2])) ∨\n",
     "(base a : B256) : Prop :=\n"),
    ("appealed outcome without the settlement", "Board/FinalizeAppealed.lean",
     "(a + Bytes.toB256 [2])) ∨\n  ∃ d3 : Devm, PayOutcome sevm d base (ruledOf (d3.getStorVal sevm.currentTarget a))\n    (d3.getStorVal sevm.currentTarget (base + Bytes.toB256 [1]))",
     "(a + Bytes.toB256 [2]))"),
    ("appealed ruling read from the next word", "Board/FinalizeAppealed.lean",
     "PayOutcome sevm d base (ruledOf (d3.getStorVal sevm.currentTarget a))",
     "PayOutcome sevm d base (ruledOf (d3.getStorVal sevm.currentTarget (a + Bytes.toB256 [1])))"),
    ("appealed walk run on a ruled task", "Board/FinalizeAppealed.lean",
     "    (hstatus : statusOf (R.devm.getStorVal R.sevm.currentTarget\n        (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 9)",
     "    (hstatus : statusOf (R.devm.getStorVal R.sevm.currentTarget\n        (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 8)"),
    ("appealed walk without its status premise", "Board/FinalizeAppealed.lean",
     "    (hstatus : statusOf (R.devm.getStorVal R.sevm.currentTarget\n        (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 9)\n",
     ""),
    ("bond payout to the third word's address", "Board/Bond.lean",
     "      TransferAt T.d tokenWord (addrMask &&& b.getStorVal sevm.currentTarget (a + Bytes.toB256 [1]))\n        (mask128 &&& b.getStorVal sevm.currentTarget (a + Bytes.toB256 [2])) := by\n  unfold t_2f85_c114 at run",
     "      TransferAt T.d tokenWord (addrMask &&& b.getStorVal sevm.currentTarget (a + Bytes.toB256 [2]))\n        (mask128 &&& b.getStorVal sevm.currentTarget (a + Bytes.toB256 [2])) := by\n  unfold t_2f85_c114 at run"),
    ("bond payout entry run with a nonzero first argument", "Board/Bond.lean",
     "    (run : Reach P cert.prog sevm ⟨St b (0 :: a :: base :: id :: ρ :: S) M G, t_2f85_c114, []⟩ T)",
     "    (run : Reach P cert.prog sevm ⟨St b (1 :: a :: base :: id :: ρ :: S) M G, t_2f85_c114, []⟩ T)"),
    ("combined walk reads the ruling from the accepted flag", "Board/FinalizeAll.lean",
     "(ruledOf (R.devm.getStorVal R.sevm.currentTarget (mapSlot (Sevm.argWord R.sevm 0) 11)))",
     "(acceptedOf (R.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1)))"),
    ("combined walk refunds the second word's address", "Board/FinalizeAll.lean",
     "(addrMask &&& N.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0)))",
     "(addrMask &&& N.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1))"),
    ("combined walk reads the accepted flag from the ruling slot", "Board/FinalizeAll.lean",
     "          (acceptedOf (R.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1)))",
     "          (acceptedOf (R.devm.getStorVal R.sevm.currentTarget (mapSlot (Sevm.argWord R.sevm 0) 11)))"),
    ("combined walk without the appealed clause", "Board/FinalizeAll.lean",
     " ∨\n      (statusOf (R.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 9 ∧\n        AppealOutcome R.sevm N.devm (taskSlot (Sevm.argWord R.sevm 0))\n          (mapSlot (Sevm.argWord R.sevm 0) 11))) := by",
     ") := by"),
    ("combined walk refunds a graded task", "Board/FinalizeAll.lean",
     "= 3) ∧\n        (ReleaseCall N.devm",
     "= 4) ∧\n        (ReleaseCall N.devm"),
    ("combined walk with the ruled clause on a graded task", "Board/FinalizeAll.lean",
     "(statusOf (R.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 8 ∧\n        PayOutcome",
     "(statusOf (R.devm.getStorVal R.sevm.currentTarget (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 4 ∧\n        PayOutcome"),
    ("settled walk run on a graded task", "Board/FinalizeSettled.lean",
     "(taskSlot (Sevm.argWord R.sevm 0) + 1)) = 6)",
     "(taskSlot (Sevm.argWord R.sevm 0) + 1)) = 4)"),
    ("settled walk without its status premise", "Board/FinalizeSettled.lean",
     "    (hstatus : statusOf (R.devm.getStorVal R.sevm.currentTarget\n        (taskSlot (Sevm.argWord R.sevm 0) + 1)) = 7)\n",
     ""),
]


def main() -> int:
    lo = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    hi = int(sys.argv[2]) if len(sys.argv) > 2 else len(MUTANTS)
    failed = 0
    with tempfile.TemporaryDirectory() as tmp:
        for i, (name, rel, old, new) in enumerate(MUTANTS, 1):
            if not lo <= i <= hi:
                continue
            source = pathlib.Path(BASE, rel).read_text()
            if source.count(old) not in (1, 2):
                print(f"S{i:02d} {name}: pattern not found once or twice in {rel}")
                failed += 1
                continue
            path = pathlib.Path(tmp, f"S{i:02d}.lean")
            path.write_text(source.replace(old, new))
            run = subprocess.run(["lake", "env", "lean", str(path)], capture_output=True, text=True)
            if run.returncode == 0:
                print(f"S{i:02d} {name}: ELABORATED")
                failed += 1
            else:
                first = next((l for l in run.stdout.splitlines() if "error" in l), "error")
                print(f"S{i:02d} {name}: rejected ({first.split(': error: ')[-1][:70]})")
    ran = min(hi, len(MUTANTS)) - lo + 1
    print(f"{ran - failed} of {ran} statement mutants rejected")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
