import Q484.SingleCrystal.CurveFieldRoot
namespace Q484.JointCrystal
open Q484.Division

theorem chainNodeField {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L] [IsGalois K L]
    [IsAlgClosed L] [CharZero L] [Algebra L ℂ] {G : Type} [AddCommGroup G]
    [DistribMulAction (L ≃ₐ[K] L) G] (M : IntermediateField K L)
    (N : ℕ) [NeZero N] (Q : G) {H J : Subgroup (L ≃ₐ[K] L)}
    (fixing : M.fixingSubgroup = divStabilizer K L N Q ⊓ H ⊓ J) :
    ∃ τ : M →ₐ[ℚ] ℂ, (∀ z : M, τ z = algebraMap L ℂ z.val) ∧
      ∃ ζ : M, ζ ^ N = 1 ∧ τ ζ = ZMod.stdAddChar (1 : ZMod N) := by
  let τ : M →ₐ[ℚ] ℂ := ((algebraMap L ℂ).comp (algebraMap M L)).toRatAlgHom
  refine ⟨τ, fun _ => rfl, curveFieldRoot M N Q ?_ τ (fun _ => rfl)⟩
  rw [fixing]
  exact le_trans inf_le_left inf_le_left

#print axioms chainNodeField
end Q484.JointCrystal
