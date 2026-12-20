import Q484.HeightFull.VectorLocalReduce

namespace Q484.HeightFull
open MvPolynomial

theorem vectorShortReduce {K F : Type} [Field K] [Field F] [Algebra K F]
    (R : Subalgebra K F) (s x y : F) (a b : K)
    (curve : y^2 = x^3 + algebraMap K F a * x + algebraMap K F b)
    (parameter : s*y = -x) (hx : x ≠ 0) (hs : s ≠ 0)
    (hsR : s ∈ R) (hu : x⁻¹ ∈ R)
    (res : ∀ r ∈ R, ∃ a : K, ∃ b ∈ R, r = algebraMap K F a + s * b)
    (n : ℕ) (f : F) (hf : s^n * f ∈ R) :
    ∃ (p : MvPolynomial (Fin 2) K) (c : K),
      f - aeval ![x,-y] p - algebraMap K F c / s ∈ R := by
  have h : ∃ d ∈ R, s^2 * x = 1 + s*d := by
    refine ⟨-(s * (algebraMap K F a * x⁻¹ + algebraMap K F b * (x⁻¹)^2)),
      R.neg_mem (R.mul_mem hsR (R.add_mem (R.mul_mem (R.algebraMap_mem _) hu)
        (R.mul_mem (R.algebraMap_mem _) (R.pow_mem hu 2)))),?_⟩
    have eq : s^2 * y^2 = x^2 := by rw [← mul_pow,parameter,neg_sq]
    field_simp
    linear_combination eq - s^2 * curve
  have hy : s^3 * (-y) = s^2 * x := by
    rw [pow_succ,mul_assoc,mul_neg,parameter,neg_neg]
  exact vectorLocalReduce R s x (-y) hs hsR res h (by rw [hy]; exact h) n f hf

#print axioms vectorShortReduce
end Q484.HeightFull
