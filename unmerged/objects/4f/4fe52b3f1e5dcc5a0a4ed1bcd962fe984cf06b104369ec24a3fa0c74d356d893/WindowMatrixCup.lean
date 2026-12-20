import Q484.CrystalFull.TransportShiftBasis
namespace Q484.JointCrystal
open Module

theorem windowMatrixCup {K M N : Type} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (r : Basis (Fin 2) K M) (s : Basis (Fin 2) K N)
    (cmp : M ≃ₗ[K] N) (det : (LinearMap.toMatrix r s cmp.toLinearMap).det = 1) :
    ∃ pair : N →ₗ[K] N →ₗ[K] K,
      pair (s 0) (s 0) = 0 ∧ pair (s 1) (s 1) = 0 ∧
      pair (s 0) (s 1) = algebraMap K K 1 ∧
      pair (s 1) (s 0) = -algebraMap K K 1 ∧
      pair (cmp (r 0)) (cmp (r 1)) = algebraMap K K 1 := by
  refine ⟨(s.coord 0).smulRight (s.coord 1) - (s.coord 1).smulRight (s.coord 0), ?_, ?_, ?_, ?_, ?_⟩
  · simp [Basis.coord_apply]
  · simp [Basis.coord_apply]
  · simp [Basis.coord_apply]
  · simp [Basis.coord_apply]
  · rw [Matrix.det_fin_two] at det
    simp only [LinearMap.toMatrix_apply, LinearEquiv.coe_coe] at det
    simp only [LinearMap.sub_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
      smul_eq_mul, Basis.coord_apply, map_one]
    rw [mul_comm (s.repr (cmp (r 0)) 1)]
    exact det

#print axioms windowMatrixCup
end Q484.JointCrystal
