# Contract set 3.7.0: the chain, addresses and bytes the proofs are checked against, and the modules
# that hold them. Sourced by check.sh when SET=3.7.0. Until 3.7.0 is deployed on mainnet these are its
# BrainChain testnet deployment (chain 274630, block 7981); scripts/set370-mainnet.sh rewrites this
# file, the bytes in onchain/ and the immutables in the proofs for the mainnet deployment.
CHAIN_ID=0x430c6
CHAIN_DEC=274630
RPC_URL=${USER_RPC_URL:-https://rpc.testnet.usebrainchain.com}
OTHER_SETS='^Blanc/Lift/BrainChain/(Gate|GateWs|Board|BoardWs|Executor)/'

# name, address, runtime size, runtime sha256
CONTRACTS=(
  "gate 0xF5F004c9B5485bf0e96646ccf76bCdAC5Eec4A1C 1480 37fc4572abd6b60802c0c0ebd5f4da6b57b36725702a6859e440e6743480a325"
  "board 0x3927a2df39A0704573D1C00D0C11e3F77fff93Ec 18382 71cedf7f3d9c5b33728f4abe1260bdccbb4e321c5522144d34a9e3d6f9b5efd0"
  "executor 0xa8422146BB0A66669f43e19460b793A1D375Ad8e 10011 21481104388a0412b43088c1a11edbdc5a8ba62f1b5c9e763db7e060253c06ae"
  "log 0x38143da17afAE4C994427744315348c904913B86 6161 9be40336fa099c9a7be8a6759878540e8f3661777a1783d00c2723ce9df8f76f"
)

MODULES=(
  Blanc.Lift.BrainChain.V370.Gate.Cert Blanc.Lift.BrainChain.V370.Gate.Check Blanc.Lift.BrainChain.V370.Gate.Jumps
  Blanc.Lift.BrainChain.V370.GateWs.Ann Blanc.Lift.BrainChain.V370.GateWs.Check0 Blanc.Lift.BrainChain.V370.GateWs.Check
  Blanc.Lift.BrainChain.V370.Board.Cert Blanc.Lift.BrainChain.V370.Board.CheckTries
  Blanc.Lift.BrainChain.V370.Board.CheckPart0 Blanc.Lift.BrainChain.V370.Board.CheckPart1 Blanc.Lift.BrainChain.V370.Board.CheckPart2 Blanc.Lift.BrainChain.V370.Board.CheckPart3
  Blanc.Lift.BrainChain.V370.Board.Check Blanc.Lift.BrainChain.V370.Board.Jumps
  Blanc.Lift.BrainChain.V370.BoardWs.Ann Blanc.Lift.BrainChain.V370.BoardWs.Check0 Blanc.Lift.BrainChain.V370.BoardWs.Check1 Blanc.Lift.BrainChain.V370.BoardWs.Check2 Blanc.Lift.BrainChain.V370.BoardWs.Check3 Blanc.Lift.BrainChain.V370.BoardWs.Check
  Blanc.Lift.BrainChain.V370.Executor.Cert Blanc.Lift.BrainChain.V370.Executor.CheckTries
  Blanc.Lift.BrainChain.V370.Executor.CheckPart0 Blanc.Lift.BrainChain.V370.Executor.CheckPart1 Blanc.Lift.BrainChain.V370.Executor.CheckPart2 Blanc.Lift.BrainChain.V370.Executor.CheckPart3
  Blanc.Lift.BrainChain.V370.Executor.Check Blanc.Lift.BrainChain.V370.Executor.Jumps
  Blanc.Lift.BrainChain.Log.Cert Blanc.Lift.BrainChain.Log.CheckTries Blanc.Lift.BrainChain.Log.CheckPart0 Blanc.Lift.BrainChain.Log.CheckPart1 Blanc.Lift.BrainChain.Log.CheckPart2 Blanc.Lift.BrainChain.Log.CheckPart3
  Blanc.Lift.BrainChain.Log.Check Blanc.Lift.BrainChain.Log.Jumps
  Blanc.Lift.BrainChain.LogWs.Ann Blanc.Lift.BrainChain.LogWs.Check0 Blanc.Lift.BrainChain.LogWs.Check1 Blanc.Lift.BrainChain.LogWs.Check2 Blanc.Lift.BrainChain.LogWs.Check3 Blanc.Lift.BrainChain.LogWs.Check
  Blanc.Lift.BrainChain.Walk Blanc.Lift.BrainChain.Query Blanc.Lift.BrainChain.ReachKit
  Blanc.Lift.BrainChain.V370.Gate.Guards Blanc.Lift.BrainChain.V370.Gate.Writes Blanc.Lift.BrainChain.V370.Board.Guards Blanc.Lift.BrainChain.V370.Board.Writes
  Blanc.Lift.BrainChain.V370.Executor.Guards Blanc.Lift.BrainChain.V370.Executor.Execute Blanc.Lift.BrainChain.V370.Executor.Marks
  Blanc.Lift.BrainChain.V370.Board.Transfer Blanc.Lift.BrainChain.V370.Board.Settle Blanc.Lift.BrainChain.V370.Board.Finalize Blanc.Lift.BrainChain.V370.Board.Pay Blanc.Lift.BrainChain.V370.Board.PaySettle
  Blanc.Lift.BrainChain.V370.Board.FinalizePay Blanc.Lift.BrainChain.V370.Board.FinalizeRuled Blanc.Lift.BrainChain.V370.Board.Bond Blanc.Lift.BrainChain.V370.Board.FinalizeAppealed
  Blanc.Lift.BrainChain.V370.Board.FinalizeSettled Blanc.Lift.BrainChain.V370.Board.FinalizeAll
  Blanc.Lift.BrainChain.V370.Board.Ruling Blanc.Lift.BrainChain.V370.Board.RuleWalk Blanc.Lift.BrainChain.V370.Board.RulePays Blanc.Lift.BrainChain.V370.Board.AppealWalk Blanc.Lift.BrainChain.V370.Board.AppealPays
  Blanc.Lift.BrainChain.V370.Board.MemFacts Blanc.Lift.BrainChain.V370.Board.MemStore Blanc.Lift.BrainChain.V370.Board.RecordDecode Blanc.Lift.BrainChain.V370.Board.MemLemmas
  Blanc.Lift.BrainChain.V370.Board.TailLog Blanc.Lift.BrainChain.V370.Board.RulingLog Blanc.Lift.BrainChain.V370.Board.RulePaysLog Blanc.Lift.BrainChain.V370.Board.AppealLog
  Blanc.Lift.BrainChain.Log.Guards Blanc.Lift.BrainChain.Log.Writes
)
