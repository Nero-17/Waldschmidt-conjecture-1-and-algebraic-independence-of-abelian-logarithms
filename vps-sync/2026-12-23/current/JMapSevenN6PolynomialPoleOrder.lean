import Mathlib

namespace Q484.PackSeven
open MvPolynomial

/-- Pad each monomial to the same order without dividing by the local equation. -/
theorem n6PolynomialPoleOrder {K A B Z : Type*} [Field K]
    [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (φ : A →ₐ[K] B) (h : A) (G : Z → B) (b : Z → A) (N : ℕ)
    (hb : ∀ z, φ (b z) = φ h ^ N * G z)
    (Q : MvPolynomial Z K) (d : ℕ) (hd : Q.totalDegree ≤ d) :
    ∃ a : A, φ a = φ h ^ (N * d) * aeval G Q := by
  classical
  let liftTerm := fun α : Z →₀ ℕ =>
    (h ^ N) ^ (d - ∑ z ∈ α.support, α z) *
      (algebraMap K A (Q.coeff α) * ∏ z ∈ α.support, b z ^ α z)
  have term (α : Z →₀ ℕ) (hα : α ∈ Q.support) :
      φ (liftTerm α) = φ h ^ (N * d) * aeval G (monomial α (Q.coeff α)) := by
    have hdeg : (∑ z ∈ α.support, α z) ≤ d := (le_totalDegree hα).trans hd
    have pad : (φ h ^ N) ^ (d - ∑ z ∈ α.support, α z) *
        (φ h ^ N) ^ (∑ z ∈ α.support, α z) = φ h ^ (N * d) := by
      rw [← pow_add, Nat.sub_add_cancel hdeg, pow_mul]
    simp only [liftTerm, map_mul, map_pow, map_prod, φ.commutes, hb, mul_pow,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aeval_monomial, Finsupp.prod]
    rw [← pad]
    ring
  refine ⟨∑ α ∈ Q.support, liftTerm α, ?_⟩
  have evalSum := congrArg (aeval G : MvPolynomial Z K →ₐ[K] B) Q.as_sum
  rw [map_sum] at evalSum
  rw [map_sum, evalSum, Finset.mul_sum]
  exact Finset.sum_congr rfl term

#print axioms n6PolynomialPoleOrder
end Q484.PackSeven
