import Q484.SingleCrystal.WindowBernardi

namespace Q484.Signed
open Q484.JointCrystal Module
open scoped TensorProduct
variable (Wint : WeierstrassCurve.Affine ℤ)
local notation "Wq" => (Wint.baseChange ℚ)
local notation "MW" => (ℚ ⊗[ℤ] WeierstrassCurve.Affine.Point Wq)

noncomputable def windowIntegralEquiv :
    BernardiRationalPoints Wint ≃+ (Wint.baseChange ℚ).Point := AddEquiv.refl _

variable [Module.Finite ℤ (Wint.baseChange ℚ).Point] {I : Type} (idx : I ≃ Fin (finrank ℚ MW))

noncomputable def windowIntegralBasis : Basis I ℚ MW :=
  (mordell_basis (Wint.baseChange ℚ).Point (mordell_basis_lifts (Wint.baseChange ℚ).Point).choose
    (mordell_basis_lifts (Wint.baseChange ℚ).Point).choose_spec.choose
    (mordell_basis_lifts (Wint.baseChange ℚ).Point).choose_spec.choose_spec).choose.reindex idx.symm

set_option maxHeartbeats 2400000 in
theorem windowIntegralRep (i : I) :
    windowBernardiIncl Wq (windowIntegralEquiv Wint)
      (windowBernardiLift Wq (windowIntegralEquiv Wint) (idx i)) = windowIntegralBasis Wint idx i := by
  unfold windowIntegralBasis
  rw [Basis.reindex_apply, Equiv.symm_symm]
  exact windowBernardiRep Wq (windowIntegralEquiv Wint) (idx i)

#print axioms windowIntegralRep
end Q484.Signed



