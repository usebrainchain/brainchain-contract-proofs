#!/usr/bin/env python3
"""Statement mutants for contract set 3.7.0. Each copy of a proof module changes one thing a
theorem states, keeps the proofs, and must fail to elaborate. Run from the patched Blanc tree
(work/blanc after SET=3.7.0 ./check.sh):

    python3 -I <repo>/set-3.7.0/controls/statement-mutants.py [first last]

The mutants are the 3.6.0 ones (controls/statement-mutants.py) read against the 3.7.0 modules:
the same rename the proofs went through (namespace V370, the set's immutables, task records at
mapping slot 11 and appeal records at 12, the 3.7.0 node names), applied to the original and to the
mutated text alike, so a mutant that moved a value by one still moves it by one. The DecisionLog
mutants apply unchanged. Then the 3.7.0 additions below.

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

# The testnet values of contract set 3.7.0; scripts/set370-mainnet.sh rewrites them for mainnet.
IMMUTABLES = {
    "dfefbdbf680568e8dc44abbbd657c0701964cc8c": "8d4b5d7e287ddf83c440a19b2dd6037f58723660",
    "53e0137e45c8bac1018802ad36060cdda3b159f0": "38143da17afae4c994427744315348c904913b86",
    "8ebfece96c0aef7fd23425d846a302a552c8c451": "c4ec72794bf3ce9ba1de4b38085464c2eb0cdcf2",
    "1fd895474772081b20914839a9dd9042bcb60ff0": "4405c0e7494bc45199a4b7f86beb970d75984e3a",
}
NODES = {"t_2f85_c114": "t_3308_c121"}
SLOT = {10: 11, 11: 12, 12: 13}


def port(text: str) -> str:
    for old, new in IMMUTABLES.items():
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


# Entry numbers moved with the new bytes (entries 55 and 54 of 3.6.0 are 63 and 62).
OVERRIDES = {
    "ruling check's reachable entries lose the confirmation read":
        ("def E148 : List Nat := [6, 62, 63, 128,", "def E148 : List Nat := [6, 62, 128,"),
}
MUTANTS = [(name, path(rel), *OVERRIDES.get(name, (port(old), port(new)))) for name, rel, old, new in m360.MUTANTS]
MUTANTS += [
    ("3.7.0: task records read from mapping slot 10, the 3.6.0 slot", "V370/Board/Finalize.lean",
     "def taskSlot (id : B256) : B256 := mapSlot id 11", "def taskSlot (id : B256) : B256 := mapSlot id 10"),
    ("3.7.0: a window's close leaves storage as it found it, claimed for slot 0 only",
     "V370/Board/Finalize.lean",
     "    ∃ (G' : Nat) (w : B256) (b' : Devm), D = St b' (w :: S) M G' ∧\n      ∀ a k, b'.getStorVal a k = b.getStorVal a k := by\n  unfold t_2eb2_c116 at run",
     "    ∃ (G' : Nat) (w : B256) (b' : Devm), D = St b' (w :: S) M G' ∧\n      ∀ a k, b'.getStorVal a k = b.getStorVal a 0 := by\n  unfold t_2eb2_c116 at run"),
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
            if old == new or source.count(old) not in (1, 2):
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
