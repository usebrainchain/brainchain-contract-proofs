import Blanc.Lift.BrainChain.Gate.Cert
import Blanc.Lift.BrainChain.Board.Cert
import Blanc.Lift.BrainChain.Executor.Cert
import Blanc.Lift.BrainChain.Log.Cert

/-!
# The bytes the proofs are about

Prints each certified runtime that a theorem names in its `F.sevm.code = code` premise, one line
per contract: its name and its bytes as lowercase hex. `check.sh` hashes each and compares it with
the code BrainChain returns for the contract's address: mainnet for the first three, testnet for
the DecisionLog of contract set 3.7.0.
-/

def hexByte (b : UInt8) : String :=
  let d := Nat.toDigits 16 b.toNat
  (if d.length < 2 then '0' :: d else d).foldl String.push ""

def hexOf (code : ByteArray) : String :=
  "0x" ++ String.join (code.data.toList.map hexByte)

#eval IO.println ("gate " ++ hexOf Blanc.Lift.BrainChain.Gate.code)
#eval IO.println ("board " ++ hexOf Blanc.Lift.BrainChain.Board.code)
#eval IO.println ("executor " ++ hexOf Blanc.Lift.BrainChain.Executor.code)
#eval IO.println ("log " ++ hexOf Blanc.Lift.BrainChain.Log.code)
