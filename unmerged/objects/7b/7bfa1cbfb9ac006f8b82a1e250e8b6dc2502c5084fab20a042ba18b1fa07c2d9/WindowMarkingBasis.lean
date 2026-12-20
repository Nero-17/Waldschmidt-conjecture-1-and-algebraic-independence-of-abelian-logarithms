import Q484.SingleCrystal.CurveActualSigned
namespace Q484.JointCrystal
open Module Q484.Signed
open scoped TensorProduct

theorem windowMarkingBasis (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point] :
    actualWindowBasis Wq (Equiv.refl _) =
      let base := (mordell_basis_lifts Wq.Point).choose
      let points := (mordell_basis_lifts Wq.Point).choose_spec.choose
      let lifted := (mordell_basis_lifts Wq.Point).choose_spec.choose_spec
      (mordell_basis Wq.Point base points lifted).choose := by
  ext i
  simp [actualWindowBasis]

#print axioms windowMarkingBasis
end Q484.JointCrystal
