import Q484.SingleCrystal.CurveFieldRoot

namespace Q484.Katz
open Q484.Division Q484.JointCrystal

theorem entry77IncomingRoot {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L]
    [IsGalois K L] [IsAlgClosed L] [CharZero L] [Algebra L ℂ]
    {G : Type} [AddCommGroup G] [DistribMulAction (L ≃ₐ[K] L) G]
    (M : IntermediateField K L) (n : ℕ) [NeZero n] (Q : G)
    {H J : Subgroup (L ≃ₐ[K] L)}
    (fixing : M.fixingSubgroup = divStabilizer K L n Q ⊓ H ⊓ J) :
    ∃ ζ : M, ζ ^ n = 1 ∧ algebraMap M ℂ ζ = ZMod.stdAddChar (1 : ZMod n) := by
  apply curveFieldRoot M n Q _ (algebraMap M ℂ).toRatAlgHom (fun _ => rfl)
  rw [fixing]
  exact le_trans inf_le_left inf_le_left

#print axioms entry77IncomingRoot
end Q484.Katz
