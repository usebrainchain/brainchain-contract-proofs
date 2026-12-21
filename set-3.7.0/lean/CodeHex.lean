import Blanc.Lift.BrainChain.V370.Gate.Cert
import Blanc.Lift.BrainChain.V370.Board.Cert
import Blanc.Lift.BrainChain.V370.Executor.Cert
import Blanc.Lift.BrainChain.Log.Cert
import Blanc.Lift.BrainChain.V370.Staking.Cert

/-!
# The bytes the contract set 3.7.0 proofs are about

Prints each certified runtime that a theorem names in its `F.sevm.code = code` premise, one line
per contract: its name and its bytes as lowercase hex. `SET=3.7.0 ./check.sh` hashes each and
compares it with the code the chain in `set-3.7.0/set.sh` returns for the contract's address.
-/

def hexByte (b : UInt8) : String :=
  let d := Nat.toDigits 16 b.toNat
  (if d.length < 2 then '0' :: d else d).foldl String.push ""

def hexOf (code : ByteArray) : String :=
  "0x" ++ String.join (code.data.toList.map hexByte)

#eval IO.println ("gate " ++ hexOf Blanc.Lift.BrainChain.V370.Gate.code)
#eval IO.println ("board " ++ hexOf Blanc.Lift.BrainChain.V370.Board.code)
#eval IO.println ("executor " ++ hexOf Blanc.Lift.BrainChain.V370.Executor.code)
#eval IO.println ("log " ++ hexOf Blanc.Lift.BrainChain.Log.code)
#eval IO.println ("staking " ++ hexOf Blanc.Lift.BrainChain.V370.Staking.code)
