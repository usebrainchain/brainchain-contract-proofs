#!/usr/bin/env python3
"""Statement mutants for contract set 3.7.0. Each copy of a proof module changes one thing a
theorem states, keeps the proofs, and must fail to elaborate. Run from the patched Blanc tree
(work/blanc after SET=3.7.0 ./check.sh):

    python3 -I <repo>/set-3.7.0/controls/statement-mutants.py [first last]

The mutants are the 3.6.0 ones (controls/statement-mutants.py) read against the 3.7.0 modules:
the same rename the proofs went through (namespace V370, the set's immutables, task records at
mapping slot 11 and appeal records at 12, the 3.7.0 node names), applied to the original and to the
mutated text alike, so a mutant that moved a value by one still moves it by one (an immutable plus
one is ported to the new immutable plus one). The DecisionLog mutants apply unchanged.

Two 3.6.0 statements were restated for the final 3.7.0 bytes, and their mutants follow them:
`pausedWord_writes` is `pausedWord_writes_posts` (S012 leaves out setGuardian there) and
`execute_marks_before_call` is `execute_marks_before_calls` (S020 claims every external
instruction is a STATICCALL). Then the 3.7.0 additions below: the board's verdict signer and its
admin, the restated executor theorem, worker staking, and the verdict theorems' replies, nodes and
premises.

Exits 0 when every mutant is rejected, 1 when one elaborates or no longer applies.
"""
import importlib.util
import pathlib
import re
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
BASE = "Blanc/Lift/BrainChain"

spec = importlib.util.spec_from_file_location("m360", HERE.parent.parent / "controls" / "statement-mutants.py")
m360 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m360)

# The values of contract set 3.7.0 the pins hold: its mainnet deployment's, as scripts/set370-mainnet.sh wrote them.
IMMUTABLES = {
    "dfefbdbf680568e8dc44abbbd657c0701964cc8c": "dfefbdbf680568e8dc44abbbd657c0701964cc8c",
    "53e0137e45c8bac1018802ad36060cdda3b159f0": "664c6b5fd144b3f6faeaf3a8e61187382dcf6193",
    "8ebfece96c0aef7fd23425d846a302a552c8c451": "8ebfece96c0aef7fd23425d846a302a552c8c451",
    "1fd895474772081b20914839a9dd9042bcb60ff0": "1fd895474772081b20914839a9dd9042bcb60ff0",
}
NODES = {"t_2f85_c114": "t_323b_c143"}
SLOT = {10: 11, 11: 12, 12: 13}


def plus_one(adr: str) -> str:
    return f"{int(adr, 16) + 1:040x}"


def port(text: str) -> str:
    pairs = list(IMMUTABLES.items())
    pairs += [(plus_one(old), plus_one(new)) for old, new in IMMUTABLES.items()]
    for old, new in pairs:
        text = re.sub("0x" + old, "0x" + new, text, flags=re.I)
        pat = re.compile(r",\s*".join("0x" + old[i:i + 2] for i in range(0, 40, 2)), re.I)
        text = pat.sub(lambda m, new=new: "".join(
            a + b for a, b in zip([""] + re.findall(r",\s*", m.group(0)),
                                  ["0x" + new[i:i + 2] for i in range(0, 40, 2)])), text)
    for old, new in NODES.items():
        text = text.replace(old, new)
    arg = r"(?:\w+|\((?:[^()]|\((?:[^()]|\([^()]*\))*\))*\))"
    text = re.sub(r"(mapSlot " + arg + r" )(1[0-2])\b", lambda m: m.group(1) + str(SLOT[int(m.group(2))]), text)
    text = re.sub(r"(Bytes\.toB256 \[)(1[0-2])\]", lambda m: f"{m.group(1)}{SLOT[int(m.group(2))]}]", text)
    text = re.sub(r"\[0x0([a-c])\]", lambda m: f"[0x{SLOT[int(m.group(1), 16)]:02x}]", text)
    text = re.sub(r"\bapart1([0-2])\b", lambda m: f"apart{SLOT[10 + int(m.group(1))]}", text)
    return text


def path(rel: str) -> str:
    return rel if rel.startswith("Log/") else "V370/" + rel


# Entry numbers moved with the new bytes (entries 55 and 54 of 3.6.0 are 70 and 69). Two statements
# were restated: the paused word is also written by postRuleGraded, and execute also makes a
# STATICCALL (to the DecisionLog, after the mark).
OVERRIDES = {
    "ruling check's reachable entries lose the confirmation read":
        ("def E148 : List Nat := [6, 69, 70, 153,", "def E148 : List Nat := [6, 69, 153,"),
    "paused word written by setGuardian is left out":
        ("    Sevm.selector root.sevm = setPausedSelector ∨ Sevm.selector root.sevm = setGuardianSelector ∨\n"
         "      Sevm.selector root.sevm = postSelector ∨\n"
         "      Sevm.selector root.sevm = postRuleGradedSelector ∨ HashSlot root.sevm 5 := by",
         "    Sevm.selector root.sevm = setPausedSelector ∨\n"
         "      Sevm.selector root.sevm = postSelector ∨\n"
         "      Sevm.selector root.sevm = postRuleGradedSelector ∨ HashSlot root.sevm 5 := by"),
    "the external instruction is a STATICCALL":
        ("    (x = .staticcall ∨ x = .call) ∧\n      N.devm.getStorVal", "    x = .staticcall ∧\n      N.devm.getStorVal"),
}
# The premises-at-once proofs restate the settled walks' status premises in their no-call corollaries,
# so these two patterns occur three times in the 3.7.0 FinalizeSettled.lean.
TIMES = {"settled walk run on a graded task": 3, "settled walk without its status premise": 3}
MUTANTS = [(name, path(rel), *OVERRIDES.get(name, (port(old), port(new)))) for name, rel, old, new in m360.MUTANTS]
M360 = {name: (old, new) for name, rel, old, new in m360.MUTANTS}
MUTANTS += [
    ("3.7.0: task records read from mapping slot 10, the 3.6.0 slot", "V370/Board/Finalize.lean",
     "def taskSlot (id : B256) : B256 := mapSlot id 11", "def taskSlot (id : B256) : B256 := mapSlot id 10"),
    ("3.7.0: a window's close leaves storage as it found it, claimed for slot 0 only",
     "V370/Board/Finalize.lean",
     "    ∃ (G' : Nat) (w : B256) (b' : Devm), D = St b' (w :: S) M G' ∧\n      ∀ a k, b'.getStorVal a k = b.getStorVal a k := by\n  unfold t_2df4_c138 at run",
     "    ∃ (G' : Nat) (w : B256) (b' : Devm), D = St b' (w :: S) M G' ∧\n      ∀ a k, b'.getStorVal a k = b.getStorVal a 0 := by\n  unfold t_2df4_c138 at run"),
    ("3.7.0: paused word written by postRuleGraded is left out", "V370/Board/Writes.lean",
     "      Sevm.selector root.sevm = postSelector ∨\n      Sevm.selector root.sevm = postRuleGradedSelector ∨ HashSlot root.sevm 5 := by",
     "      Sevm.selector root.sevm = postSelector ∨ HashSlot root.sevm 5 := by"),
    ("3.7.0: verdict signer's writes claimed for slot 14", "V370/Board/Writes.lean",
     "    (slot : write.key = 15) :", "    (slot : write.key = 14) :"),
    ("3.7.0: verdict signer written by setVerdictSigner is left out", "V370/Board/Writes.lean",
     "    Sevm.selector root.sevm = setVerdictSignerSelector ∨ Sevm.selector root.sevm = postSelector ∨\n"
     "      Sevm.selector root.sevm = postRuleGradedSelector ∨ HashSlot root.sevm 15 := by",
     "    Sevm.selector root.sevm = postSelector ∨\n"
     "      Sevm.selector root.sevm = postRuleGradedSelector ∨ HashSlot root.sevm 15 := by"),
    ("3.7.0: board's DecisionLog moved by one", "V370/Board/Admin.lean",
     *map(port, M360["executor's DecisionLog moved by one"])),
    ("3.7.0: board's owner() selector changed", "V370/Board/Admin.lean",
     *M360["owner() selector changed"]),
    ("3.7.0: execute's external instructions all CALLs", "V370/Executor/Marks.lean",
     "    (x = .staticcall ∨ x = .call) ∧\n      N.devm.getStorVal", "    x = .call ∧\n      N.devm.getStorVal"),
    ("3.7.0: staking owner read from slot 0", "V370/Staking/Guards.lean",
     "def ownerIn (sevm : Sevm) (b : Devm) : Adr := (b.getStorVal sevm.currentTarget 1).toAdr",
     "def ownerIn (sevm : Sevm) (b : Devm) : Adr := (b.getStorVal sevm.currentTarget 0).toAdr"),
    ("3.7.0: slashers named by a slasher", "V370/Staking/Guards.lean",
     "    (selector : Sevm.selector F.sevm = setSlasherSelector)\n"
     "    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :\n"
     "    F.sevm.caller = ownerIn F.sevm F.devm := by",
     "    (selector : Sevm.selector F.sevm = setSlasherSelector)\n"
     "    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :\n"
     "    slasherFlag F.sevm F.devm F.sevm.caller ≠ 0 := by"),
    ("3.7.0: hold by the staking owner", "V370/Staking/Guards.lean",
     "    (selector : Sevm.selector F.sevm = holdSelector)\n"
     "    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :\n"
     "    slasherFlag F.sevm F.devm F.sevm.caller ≠ 0 := by",
     "    (selector : Sevm.selector F.sevm = holdSelector)\n"
     "    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :\n"
     "    F.sevm.caller = ownerIn F.sevm F.devm := by"),
    ("3.7.0: slashers read from mapping slot 3", "V370/Staking/Guards.lean",
     "def slasherSlot (a : Adr) : B256 := mapSlot a.toB256 2",
     "def slasherSlot (a : Adr) : B256 := mapSlot a.toB256 3"),
    ("3.7.0: slashers written outside setSlasher", "V370/Staking/Writes.lean",
     "    Sevm.selector root.sevm = setSlasherSelector ∨ OtherSlot (slasherSlot a) := by",
     "    OtherSlot (slasherSlot a) := by"),
    ("3.7.0: frame_writes claimed for setSlasher in place of release", "V370/Staking/Writes.lean",
     "      Sevm.selector root.sevm = releaseSelector ∨ Sevm.selector root.sevm = slashSelector) :",
     "      Sevm.selector root.sevm = setSlasherSelector ∨ Sevm.selector root.sevm = slashSelector) :"),
    ("3.7.0: held entries at mapping slot 6", "V370/Staking/Writes.lean",
     "w = mapSlot x 4 + 1 ∨ w = mapSlot x 5", "w = mapSlot x 4 + 1 ∨ w = mapSlot x 6"),
    ("3.7.0: verdict signer read from slot 14", "V370/Board/Verdict.lean",
     "def verdictSignerIn (sevm : Sevm) (b : Devm) : Adr := (b.getStorVal sevm.currentTarget 15).toAdr",
     "def verdictSignerIn (sevm : Sevm) (b : Devm) : Adr := (b.getStorVal sevm.currentTarget 14).toAdr"),
    ("3.7.0: signature recovered by precompile 2", "V370/Board/Verdict.lean",
     "def ecrecoverAdr : Adr := 1", "def ecrecoverAdr : Adr := 2"),
    ("3.7.0: statement hash read from record word 9", "V370/Board/Verdict.lean",
     "  b.getStorVal sevm.currentTarget (recordSlot id + 10)", "  b.getStorVal sevm.currentTarget (recordSlot id + 9)"),
    ("3.7.0: the signed verdict a rejecting one", "V370/Board/VerdictDigest.lean",
     "statementHash.toBytes ++ (1 : B256).toBytes).keccak", "statementHash.toBytes ++ (0 : B256).toBytes).keccak"),
    ("3.7.0: domain name and version swapped", "V370/Board/VerdictDigest.lean",
     "(domainTypehash.toBytes ++ nameHash.toBytes ++ versionHash.toBytes ++",
     "(domainTypehash.toBytes ++ versionHash.toBytes ++ nameHash.toBytes ++"),
    ("3.7.0: verified flag read from byte 0, the held flag", "V370/Board/VerdictGrade.lean",
     "def verifiedOf (w : B256) : B256 := 0xff &&& (w / 0x100)", "def verifiedOf (w : B256) : B256 := 0xff &&& w"),
    ("3.7.0: a paying ruling claimed verified on every task", "V370/Board/VerdictRule.lean",
     "(pay ≠ 0 → statementHashWord R.sevm R.devm (Sevm.argWord R.sevm 0) ≠ 0 →", "(pay ≠ 0 →"),
    ("3.7.0: the signed worker claimed for any worker id", "V370/Board/VerdictWorker.lean",
     "(workerIdWord F.sevm F.devm (Sevm.argWord F.sevm 0) >>> 160 = 0 →\n          workerIdWord",
     "(workerIdWord"),
    ("3.7.0: the signer's reply at no node of the run", "V370/Board/Verdict.lean",
     "StaticReply F H ecrecoverAdr input out ∧", "StaticReply H H ecrecoverAdr input out ∧"),
    ("3.7.0: the signed digest's reply at no node of the run", "V370/Board/VerdictDigest.lean",
     "        StaticReply F H ecrecoverAdr input out ∧", "        StaticReply H H ecrecoverAdr input out ∧"),
    ("3.7.0: the signed worker's reply at no node of the run", "V370/Board/VerdictWorker.lean",
     "        StaticReply F H ecrecoverAdr input out ∧", "        StaticReply H H ecrecoverAdr input out ∧"),
    ("3.7.0: verified rulings: reply premise up to the frame's first node", "V370/Board/VerdictRule.lean",
     "    (replies : CallReplies R N)\n", "    (replies : CallReplies R R)\n"),
    ("3.7.0: verified rulings: accepted flag read after the call", "V370/Board/VerdictRule.lean",
     "      RunNode R N F₃ ∧\n      (pay = acceptedOf", "      RunNode N R F₃ ∧\n      (pay = acceptedOf"),
    ("3.7.0: address 1 answers as the precompile even when delegated", "V370/Board/Premises.lean",
     "      (getDelegatedCodeAddress (G.devm.getCode 1) = none → out = ecrecoverOutput input) := by",
     "      out = ecrecoverOutput input := by"),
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
            if old == new or source.count(old) not in (1, 2, TIMES.get(name, 2)):
                print(f"S{i:03d} {name}: pattern not found once or twice in {rel}")
                failed += 1
                continue
            mutant = pathlib.Path(tmp, f"S{i:03d}.lean")
            mutant.write_text(source.replace(old, new))
            run = subprocess.run(["lake", "env", "lean", str(mutant)], capture_output=True, text=True)
            if run.returncode == 0:
                print(f"S{i:03d} {name}: ELABORATED")
                failed += 1
            else:
                first = next((l for l in run.stdout.splitlines() if "error" in l), "error")
                print(f"S{i:03d} {name}: rejected ({first.split(': error: ')[-1][:70]})")
    ran = min(hi, len(MUTANTS)) - lo + 1
    print(f"{ran - failed} of {ran} statement mutants rejected")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
