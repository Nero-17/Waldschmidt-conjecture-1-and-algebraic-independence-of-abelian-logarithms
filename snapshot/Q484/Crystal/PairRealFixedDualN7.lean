import Q484.Crystal.PairRealFixedMarkedN7

namespace Q484.JointCrystal
open Module MulOpposite

variable {K D E : Type} [Field K] [CharZero K] [Ring D] [Algebra ℚ D]
    [AddCommGroup E] [Module K E] [Module ℚ E] [IsScalarTower ℚ K E]

noncomputable def pairRealFixedPullN7 (ρ : D →ₐ[ℚ] Module.End K E) :
    Dᵐᵒᵖ →+* Module.End K (Module.Dual K E) where
  toFun a := (ρ a.unop).dualMap
  map_one' := by
    rw [unop_one,map_one]
    rfl
  map_zero' := by
    rw [unop_zero,map_zero]
    ext φ x
    exact map_zero φ
  map_add' a b := by
    rw [unop_add,map_add]
    ext φ x
    exact map_add φ _ _
  map_mul' a b := by
    rw [unop_mul,map_mul]
    rfl

theorem pairRealFixedDualN7 (w : Basis (Fin 2) K E)
    (ρ : D →ₐ[ℚ] Module.End K E) (x : D) :
    (LinearMap.toMatrix w.dualBasis w.dualBasis
      (pairRealFixedPullN7 ρ (op x))).transpose = LinearMap.toMatrix w w (ρ x) := by
  change (LinearMap.toMatrix w.dualBasis w.dualBasis (ρ x).dualMap).transpose = _
  ext i j
  rw [Matrix.transpose_apply,LinearMap.toMatrix_apply,LinearMap.toMatrix_apply]
  simp

#print axioms pairRealFixedDualN7
end Q484.JointCrystal
