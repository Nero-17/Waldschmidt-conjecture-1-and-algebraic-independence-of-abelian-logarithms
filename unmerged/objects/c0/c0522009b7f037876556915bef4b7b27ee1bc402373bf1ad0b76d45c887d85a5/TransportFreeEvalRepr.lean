import Q484.CrystalFull.TransportFreeEval
import Q484.Crystal.PDExact
namespace Q484.CrystalFull
open Q484.Crystal DividedPowerAlgebra
variable {U : Type*} [CommRing U] {I : Ideal U} (d : DividedPowers I)

theorem freeEval_repr (e : DividedPowerAlgebra U U ≃ₗ[U] (ℕ →₀ U))
    (he : ∀ m, e (dp U m (1 : U)) = Finsupp.single m 1)
    (x : U) (hx : x ∈ I) (z : DividedPowerAlgebra U U) :
    pdEvaluate d x (e z) = freeEval d x hx z := by
  have h : pdEvaluate d x = (freeEval d x hx).toLinearMap.comp e.symm.toLinearMap := by
    apply Finsupp.lhom_ext'
    intro m
    apply LinearMap.ext_ring
    change pdEvaluate d x (Finsupp.single m 1) = freeEval d x hx (e.symm (Finsupp.single m 1))
    have hm : e.symm (Finsupp.single m 1) = dp U m (1 : U) := by
      rw [← he, e.symm_apply_apply]
    rw [hm, freeEval_dp]
    simp [pdEvaluate]
  rw [h, LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply]
  rfl

#print axioms freeEval_repr
end Q484.CrystalFull
