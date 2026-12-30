# Contract set 3.7.0: the chain, addresses and bytes the proofs are checked against, and the modules
# that hold them. Sourced by check.sh when SET=3.7.0. These are its BrainChain mainnet deployment (blocks 10450 to
# 10466), written by scripts/set370-mainnet.sh from the testnet deployment the proofs were first checked against
# (chain 274630, blocks 10444 to 10469). The WorkerStaking is the one mainnet already had, which set 3.7.0 keeps.
CHAIN_ID=0x430e7
CHAIN_DEC=274663
RPC_URL=${USER_RPC_URL:-https://rpc.usebrainchain.com}
OTHER_SETS='^Blanc/Lift/BrainChain/((Gate|GateWs|Board|BoardWs|Executor)/|Witness/(BoardWorld|BoardFinalize|BoardRule|BoardGuards|Lemmas|Gate|Executor)\.lean$)'

# name, address, runtime size, runtime sha256
CONTRACTS=(
  "gate 0xebb951bebb601058c07447fff843de52518b8d46 1480 bf6ebbbb1fdc61e1d7d6fd02b0b07819006453d7ef873cec20e14f7203fe0b34"
  "board 0xa5645907327fe38667e3669f232bed4f146ac49b 21159 05535ed2a213b192b58c13f9ddc2d7c58478c6d59e51311bc622094a03becb2d"
  "executor 0xd23c314dfb2f3b2fd759d38c16444837940ee641 10598 8c5d1c7725b01fac9c2ddbb1524d3aeb73b5b11614156d4a5fe39a8aaf65aafb"
  "log 0x664c6b5fd144b3f6faeaf3a8e61187382dcf6193 6181 cd5c5ab567ed4c3c589f449c8d9c50f77fce4ea6eaf25470c2f0ca3eb29274d0"
  "staking 0x1fd895474772081b20914839a9dd9042bcb60ff0 5322 7f95b0237002593126eb06c660c56cc697d9a5f98beb7d5df3f6d292e84111c1"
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
