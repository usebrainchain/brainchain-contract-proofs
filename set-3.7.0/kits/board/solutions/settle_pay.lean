import BrainChainKit.Challenge

theorem OMA.solution : type_of% @BrainChainKit.Board.settle_pay := by
  intro P project sevm b M G T S
  exact @Blanc.Lift.BrainChain.V370.Board.settle_pay P project sevm b M G S T
