import Mathlib
namespace Q484.Height.SegreChart
theorem monomial_dehomogenize
    {I F : Type*} [Field F] (s : Finset I) (x : I → F)
    (a : I) (ha : x a ≠ 0) (d : I → ℕ) (c : F) :
    (c * ∏ i ∈ s, (x i / x a) ^ d i) * x a ^ (∑ i ∈ s, d i) =
      c * ∏ i ∈ s, x i ^ d i := by
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ ha)]
theorem homogeneous_sum_dehomogenize
    {I J F : Type*} [Field F] (s : Finset I) (t : Finset J)
    (x : I → F) (a : I) (ha : x a ≠ 0)
    (d : J → I → ℕ) (c : J → F) (D : ℕ)
    (hd : ∀ j ∈ t, ∑ i ∈ s, d j i = D) :
    (∑ j ∈ t, c j * ∏ i ∈ s, (x i / x a) ^ d j i) * x a ^ D =
      ∑ j ∈ t, c j * ∏ i ∈ s, x i ^ d j i := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [← hd j hj]
  exact monomial_dehomogenize s x a ha (d j) (c j)
end Q484.Height.SegreChart
