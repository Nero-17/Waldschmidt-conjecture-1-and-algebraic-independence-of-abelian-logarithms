import Mathlib

namespace Q484.PackSeven

/- N6Kodaira at the shifted / first / sections interpolation step of
N6WeakHarmonicJet. Instantiate S with the actual finite sample map and b
with the selected sections. The nonzero minor for that same sample matrix
must still be proved from the geometric sampling construction. Pass C to
weak kernel interpolation and independence to the moment density step. -/
theorem n6SampleMatrixInterpolation {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {m : ℕ} (S : U →ₗ[ℝ] (Fin m → ℝ)) (b : Fin m → U) :
    let M : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => S (b j) i
    IsUnit M.det →
      ∃ C : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ),
        (∀ y, S (∑ i, C y i • b i) = y) ∧ LinearIndependent ℝ b := by
  intro M hM
  have sample (x : Fin m → ℝ) : S (∑ j, x j • b j) = M.mulVec x := by
    rw [map_sum]
    funext i
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, M, Matrix.of_apply, mul_comm]
  let C := (M⁻¹).mulVecLin
  refine ⟨C,?_,?_⟩
  · intro y
    rw [sample]
    change M.mulVec ((M⁻¹).mulVec y) = y
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]
  · apply Fintype.linearIndependent_iff.mpr
    intro x hx i
    have recover : C (S (∑ j, x j • b j)) = x := by
      rw [sample]
      change (M⁻¹).mulVec (M.mulVec x) = x
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec]
    rw [hx, map_zero, map_zero] at recover
    exact congrFun recover.symm i

#print axioms n6SampleMatrixInterpolation
end Q484.PackSeven
