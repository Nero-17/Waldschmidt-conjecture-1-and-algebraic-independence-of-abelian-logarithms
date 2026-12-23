import Mathlib

namespace Q484.Arch
open scoped Classical

private theorem n6WordPower {I R : Type} [Fintype I] [CommSemiring R]
    (k : ℕ) (f : I → R) :
    (∑ w : Fin k → I, ∏ t, f (w t)) = (∑ a, f a) ^ k := by
  rw [← Fintype.prod_sum (κ := fun _ : Fin k => I) (fun _ a => f a)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/- N6Jet, TeX 842–881. At the exp(z+y) chart expansion supply the actual
   finite letter set, degrees p and coefficients c of z+y at the same rad.
   Use the first identity before weighting by 1/k! and the second for the
   absolute majorant of N6JetRadiusSeries. The finite chart representation
   and the subsequent summation over k still have to be supplied. -/
theorem n6ExponentialWordSum {I : Type} [Fintype I] {d : ℕ}
    (p : I → Fin d → ℕ) (c : I → ℂ) (rad : ℝ) (x : Fin d → ℂ) (k : ℕ) :
    let deg := fun w : Fin k → I => ∑ t, p (w t)
    let coeff := fun w : Fin k → I => ∏ t, c (w t)
    (∑ w : Fin k → I, coeff w * (rad : ℂ) ^ (∑ i, deg w i) *
      ∏ i, x i ^ deg w i) =
      (∑ a, c a * (rad : ℂ) ^ (∑ i, p a i) * ∏ i, x i ^ p a i) ^ k ∧
    (∑ w : Fin k → I, ‖coeff w * (rad : ℂ) ^ (∑ i, deg w i)‖) =
      (∑ a, ‖c a * (rad : ℂ) ^ (∑ i, p a i)‖) ^ k := by
  intro deg coeff
  have radial (w : Fin k → I) :
      coeff w * (rad : ℂ) ^ (∑ i, deg w i) =
      ∏ t, (c (w t) * (rad : ℂ) ^ (∑ i, p (w t) i)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    simp only [deg, coeff, Finset.sum_apply]
    rw [Finset.sum_comm]
  have monomial (w : Fin k → I) :
      (∏ i, x i ^ deg w i) = ∏ t, ∏ i, x i ^ p (w t) i := by
    rw [Finset.prod_comm]
    simp only [deg, Finset.sum_apply, Finset.prod_pow_eq_pow_sum]
  constructor
  · refine Eq.trans ?_ (n6WordPower k (fun a => c a * (rad : ℂ) ^ (∑ i, p a i) *
      ∏ i, x i ^ p a i))
    apply Finset.sum_congr rfl
    intro w _
    rw [radial, monomial, ← Finset.prod_mul_distrib]
  · refine Eq.trans ?_ (n6WordPower k (fun a => ‖c a * (rad : ℂ) ^ (∑ i, p a i)‖))
    apply Finset.sum_congr rfl
    intro w _
    rw [radial, norm_prod]

#print axioms n6ExponentialWordSum
end Q484.Arch
