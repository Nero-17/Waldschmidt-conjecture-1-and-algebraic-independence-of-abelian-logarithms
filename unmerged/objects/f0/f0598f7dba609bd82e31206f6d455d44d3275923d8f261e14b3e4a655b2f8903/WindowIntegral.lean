import Q484.SingleCrystal.WindowBernardi

namespace Q484.Signed
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true
open Q484.JointCrystal Module
open scoped TensorProduct
variable (Wint : WeierstrassCurve.Affine ℤ)
local notation "Wq" => (Wint.baseChange ℚ)
local notation "MW" => (ℚ ⊗[ℤ] WeierstrassCurve.Affine.Point Wq)

noncomputable def windowIntegralEquiv :
    BernardiRationalPoints Wint ≃+ (Wint.baseChange ℚ).Point := AddEquiv.refl _

variable [Module.Finite ℤ (Wint.baseChange ℚ).Point] {I : Type} (idx : I ≃ Fin (finrank ℚ MW))

noncomputable def windowIntegralBasis (idx : I ≃ Fin (finrank ℚ MW)) : Basis I ℚ MW :=
  (mordell_basis (Wint.baseChange ℚ).Point (mordell_basis_lifts (Wint.baseChange ℚ).Point).choose
    (mordell_basis_lifts (Wint.baseChange ℚ).Point).choose_spec.choose
    (mordell_basis_lifts (Wint.baseChange ℚ).Point).choose_spec.choose_spec).choose.reindex idx.symm

private theorem integralRepGeneral (A : WeierstrassCurve.Affine ℚ)
    [Module.Finite ℤ A.Point] (e : BernardiRationalPoints Wint ≃+ A.Point)
    (j : I ≃ Fin (finrank ℚ (ℚ ⊗[ℤ] A.Point))) (i : I) :
    windowBernardiIncl A e (windowBernardiLift A e (j i)) =
      ((mordell_basis A.Point (mordell_basis_lifts A.Point).choose
        (mordell_basis_lifts A.Point).choose_spec.choose
        (mordell_basis_lifts A.Point).choose_spec.choose_spec).choose.reindex j.symm) i := by
  rw [Basis.reindex_apply, Equiv.symm_symm]
  exact windowBernardiRep A e (j i)

theorem windowIntegralRep (idx : I ≃ Fin (finrank ℚ MW)) (i : I) :
    windowBernardiIncl Wq (windowIntegralEquiv Wint)
      (windowBernardiLift Wq (windowIntegralEquiv Wint) (idx i)) = windowIntegralBasis Wint idx i :=
  integralRepGeneral Wint Wq (windowIntegralEquiv Wint) idx i

#print axioms windowIntegralRep
end Q484.Signed


