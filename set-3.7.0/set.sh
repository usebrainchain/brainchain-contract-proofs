# Contract set 3.7.0: the chain, addresses and bytes the proofs are checked against, and the modules
# that hold them. Sourced by check.sh when SET=3.7.0. Until 3.7.0 is deployed on mainnet these are its
# BrainChain testnet deployment (chain 274630, blocks 10444 to 10469); scripts/set370-mainnet.sh rewrites this
# file, the bytes in onchain/ and the immutables in the proofs for the mainnet deployment.
CHAIN_ID=0x430c6
CHAIN_DEC=274630
RPC_URL=${USER_RPC_URL:-https://rpc.testnet.usebrainchain.com}
OTHER_SETS='^Blanc/Lift/BrainChain/((Gate|GateWs|Board|BoardWs|Executor)/|Witness/(BoardWorld|BoardFinalize|BoardRule|BoardGuards|Lemmas|Gate|Executor)\.lean$)'

# name, address, runtime size, runtime sha256
CONTRACTS=(
  "gate 0xf7A83eCF7DD352aB0ED7382d7355A1BEaA03a5d8 1480 4866f234b628eb9ba3f575a6978ec2848e4fd26e9de6a6588baba37fb4b85f7e"
  "board 0xD20f72a752FbDb136111e5c443e0ED4F94471b49 21159 8bb2c9513e5cabea4c6691cf673e282a8c36ebc9bf519bc7cd937238d592c92a"
  "executor 0xfb8EEb3659083c65F465bc0b374135Fe84f39CB0 10598 6de484c39cc490472f42ebb0c4c7997cd3b83562614fda0a21507cb6b29c21e1"
  "log 0xe6AF592Bd28eF095E5bA16af09EFA03f7c5deE05 6181 cd5c5ab567ed4c3c589f449c8d9c50f77fce4ea6eaf25470c2f0ca3eb29274d0"
  "staking 0xb770D0dCAF48E463e37aa04651E82b9a442EA7F1 5703 1bab07e8b79e3480a6a8cc6afa9e2ac6e3e6e874172c110654e28d50db49e35c"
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
  Blanc.Lift.BrainChain.Walk Blanc.Lift.BrainChain.Query Blanc.Lift.BrainChain.ReachKit Blanc.Lift.BrainChain.ReachQuiet
  Blanc.Lift.BrainChain.V370.Gate.Guards Blanc.Lift.BrainChain.V370.Gate.Writes Blanc.Lift.BrainChain.V370.Board.Guards Blanc.Lift.BrainChain.V370.Board.Writes Blanc.Lift.BrainChain.V370.Board.Admin Blanc.Lift.BrainChain.V370.Board.VerdictKit Blanc.Lift.BrainChain.V370.Board.Verdict Blanc.Lift.BrainChain.V370.Board.VerdictGrade Blanc.Lift.BrainChain.V370.Board.VerdictDigest Blanc.Lift.BrainChain.V370.Board.VerdictWorker
  Blanc.Lift.BrainChain.V370.Executor.Guards Blanc.Lift.BrainChain.V370.Executor.Execute Blanc.Lift.BrainChain.V370.Executor.Marks
  Blanc.Lift.BrainChain.V370.Board.Transfer Blanc.Lift.BrainChain.V370.Board.Settle Blanc.Lift.BrainChain.V370.Board.Finalize Blanc.Lift.BrainChain.V370.Board.Pay Blanc.Lift.BrainChain.V370.Board.PaySettle
  Blanc.Lift.BrainChain.V370.Board.FinalizePay Blanc.Lift.BrainChain.V370.Board.FinalizeRuled Blanc.Lift.BrainChain.V370.Board.Bond Blanc.Lift.BrainChain.V370.Board.FinalizeAppealed
  Blanc.Lift.BrainChain.V370.Board.FinalizeSettled Blanc.Lift.BrainChain.V370.Board.FinalizeAll
  Blanc.Lift.BrainChain.V370.Board.Ruling Blanc.Lift.BrainChain.V370.Board.RuleWalk Blanc.Lift.BrainChain.V370.Board.RulePays Blanc.Lift.BrainChain.V370.Board.AppealWalk Blanc.Lift.BrainChain.V370.Board.AppealPays
  Blanc.Lift.BrainChain.V370.Board.MemFacts Blanc.Lift.BrainChain.V370.Board.MemStore Blanc.Lift.BrainChain.V370.Board.RecordDecode Blanc.Lift.BrainChain.V370.Board.MemLemmas
  Blanc.Lift.BrainChain.V370.Board.TailLog Blanc.Lift.BrainChain.V370.Board.RulingLog Blanc.Lift.BrainChain.V370.Board.RulePaysLog Blanc.Lift.BrainChain.V370.Board.AppealLog Blanc.Lift.BrainChain.V370.Board.VerdictRule
  Blanc.Lift.BrainChain.Log.Guards Blanc.Lift.BrainChain.Log.Writes
  Blanc.Lift.BrainChain.V370.Staking.Cert Blanc.Lift.BrainChain.V370.Staking.CheckTries Blanc.Lift.BrainChain.V370.Staking.CheckPart0 Blanc.Lift.BrainChain.V370.Staking.CheckPart1 Blanc.Lift.BrainChain.V370.Staking.CheckPart2 Blanc.Lift.BrainChain.V370.Staking.CheckPart3
  Blanc.Lift.BrainChain.V370.Staking.Check Blanc.Lift.BrainChain.V370.Staking.Jumps
  Blanc.Lift.BrainChain.V370.StakingWs.Ann Blanc.Lift.BrainChain.V370.StakingWs.Check0 Blanc.Lift.BrainChain.V370.StakingWs.Check1 Blanc.Lift.BrainChain.V370.StakingWs.Check2 Blanc.Lift.BrainChain.V370.StakingWs.Check3 Blanc.Lift.BrainChain.V370.StakingWs.Check
  Blanc.Lift.BrainChain.V370.Staking.Guards Blanc.Lift.BrainChain.V370.Staking.Writes
  Blanc.Lift.RunReplies Blanc.Lift.RunRepliesRefute Blanc.Lift.BrainChain.V370.Board.Premises
  Blanc.Lift.BrainChain.Witness.Kit Blanc.Lift.BrainChain.Witness.Lifted Blanc.Lift.BrainChain.Witness.World Blanc.Lift.BrainChain.Witness.Static
  Blanc.Lift.BrainChain.Witness.V370.World Blanc.Lift.BrainChain.Witness.V370.Finalize Blanc.Lift.BrainChain.Witness.V370.Rule Blanc.Lift.BrainChain.Witness.V370.Verdict
  Blanc.Lift.BrainChain.Witness.V370.Guards Blanc.Lift.BrainChain.Witness.V370.Lemmas Blanc.Lift.BrainChain.Witness.V370.Gate Blanc.Lift.BrainChain.Witness.V370.Executor
  Blanc.Lift.BrainChain.Witness.V370.Log Blanc.Lift.BrainChain.Witness.V370.Staking
)
