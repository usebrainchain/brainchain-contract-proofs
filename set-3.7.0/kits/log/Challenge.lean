import Blanc.Lift.BrainChain.Log.Writes

/-!
# DecisionLog: the brain key records only while its attestation is fresh

The statements of the DecisionLog kit, about the deployed runtime of BrainChain's DecisionLog
`0x38143da17afAE4C994427744315348c904913B86` of contract set 3.7.0 on BrainChain testnet
(chain 274630), certified as `Blanc.Lift.BrainChain.Log.code` by the model this kit pins. A task
names one theorem of this file.

The first two are about one execution frame `F` running those bytes from pc 0 with an empty stack
and empty memory, on a fork Blanc covers, that finishes normally in `post`; `freshWord_writes` is
about every `SSTORE` to slot 12 a frame running them executes. The attestation verifier is the
address in slot 6 and the owner the address in slot 0 of the storage the frame starts with; slot 12
packs `attestedAt` (bytes 0 to 7) and `maxAttestationAge` (bytes 8 to 15). Nothing is assumed
about the caller, the call value, the calldata past the selector, the storage or the rest of the
world.

All three are proved in usebrainchain/brainchain-contract-proofs;
`record_requires_fresh_attestation` is the reference.
-/

namespace BrainChainKit.Log

open Jaune Blanc Blanc.Lift Blanc.Lift.WriteSite Blanc.Lift.BrainChain.Log

theorem record_requires_fresh_attestation {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = recordSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :
    attestationIn F.sevm F.devm = 0 ∨
      F.sevm.benvStat.time.toNat ≤
        attestedAtIn F.sevm F.devm + maxAttestationAgeIn F.sevm F.devm := sorry

theorem setMaxAttestationAge_requires_owner_in_bounds {F : Exec.Deriv} {post : Devm}
    (pc : F.pc = 0) (onCode : F.sevm.code = code)
    (stack : F.devm.stack = []) (memory : F.devm.memory = Mem.empty)
    (selector : Sevm.selector F.sevm = setMaxAttestationAgeSelector)
    (success : F.exn = .ok post) (fork : CoveredFork F.sevm.benvStat.fork) :
    F.sevm.caller = ownerIn F.sevm F.devm ∧
      minAttestationAge ≤ (Sevm.argWord F.sevm 0).toNat ∧
      (Sevm.argWord F.sevm 0).toNat ≤ maxAttestationAgeBound := sorry

theorem freshWord_writes {root node : Exec.Deriv} (pc : root.pc = 0)
    (onCode : root.sevm.code = code) (fork : CoveredFork root.sevm.benvStat.fork)
    (chain : Exec.Deriv.ParentPrefix root node)
    {write : Exec.StorageWrite} (found : Exec.Deriv.successfulSstore? node = some write)
    (slot : write.key = 12) :
    Sevm.selector root.sevm = setMaxAttestationAgeSelector ∨
      Sevm.selector root.sevm = setBrainSelector ∨
      Sevm.selector root.sevm = attestBrainSelector ∨ Sevm.selector root.sevm = recordSelector ∨
      HashSlot root.sevm 12 := sorry

end BrainChainKit.Log
