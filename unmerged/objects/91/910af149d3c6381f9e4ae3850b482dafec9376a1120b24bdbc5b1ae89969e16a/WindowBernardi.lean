import Q484.SignedOrders.Basis
import Q484.SingleCrystal.BernardiMarks

namespace Q484.Signed
open Q484.JointCrystal Module
open scoped TensorProduct
variable (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
    {W : WeierstrassCurve.Affine ℤ}
    (e : BernardiRationalPoints W ≃+ Wq.Point)
local notation "MW" => (ℚ ⊗[ℤ] Wq.Point)
noncomputable section

def windowBernardiLift (i : Fin (finrank ℚ MW)) : BernardiRationalPoints W :=
  e.symm ((mordell_basis_lifts Wq.Point).choose_spec.choose (finCongr (mordell_finrank Wq.Point) i))

def windowBernardiIncl : BernardiRationalPoints W →+ MW where
  toFun x := (1 : ℚ) ⊗ₜ[ℤ] e x
  map_zero' := by rw [map_zero,TensorProduct.tmul_zero]
  map_add' x y := by rw [map_add,TensorProduct.tmul_add]

theorem windowBernardiRep :
    let base := (mordell_basis_lifts Wq.Point).choose
    let points := (mordell_basis_lifts Wq.Point).choose_spec.choose
    let lifted := (mordell_basis_lifts Wq.Point).choose_spec.choose_spec
    let b := (mordell_basis Wq.Point base points lifted).choose
    ∀ i, windowBernardiIncl Wq e (windowBernardiLift Wq e i) = b i := by
  intro base points lifted b i
  change (1 : ℚ) ⊗ₜ[ℤ] e (e.symm (points (finCongr (mordell_finrank Wq.Point) i))) = _
  rw [e.apply_symm_apply]
  exact ((mordell_basis Wq.Point base points lifted).choose_spec i).symm

#print axioms windowBernardiRep
end
end Q484.Signed
