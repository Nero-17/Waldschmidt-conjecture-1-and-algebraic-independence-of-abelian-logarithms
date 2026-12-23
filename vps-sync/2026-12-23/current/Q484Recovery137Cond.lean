import Mathlib
namespace Q484.Quant
open MvPolynomial
variable {ι R K : Type*} [CommRing R] [Field K]

noncomputable def n15ClearScale (f : MvPolynomial ι R) (r : ℕ) (c : R) :
    MvPolynomial ι R :=
  ∑ m ∈ f.support, monomial m (f.coeff m * c ^ (r - m.sum fun _ e => e))

theorem n15_clear_scale_eval (φ : R →+* K) (f : MvPolynomial ι R)
    (r : ℕ) (c : R) (z : ι → K) (hr : f.totalDegree ≤ r) :
    eval (fun i => φ c * z i) (MvPolynomial.map φ (n15ClearScale f r c)) =
      φ c ^ r * eval z (MvPolynomial.map φ f) := by
  classical
  rw [← eval₂_eq_eval_map, ← eval₂_eq_eval_map, eval₂_eq φ z f, Finset.mul_sum]
  change eval₂Hom φ (fun i => φ c * z i) (n15ClearScale f r c) = _
  rw [n15ClearScale, map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hd : (∑ i ∈ m.support, m i) ≤ r := (le_totalDegree hm).trans hr
  rw [eval₂Hom_monomial, map_mul, map_pow, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  change φ (f.coeff m) * φ c ^ (r - ∑ i ∈ m.support, m i) *
    (φ c ^ (∑ i ∈ m.support, m i) * ∏ i ∈ m.support, z i ^ m i) = _
  rw [mul_assoc, ← mul_assoc (φ c ^ (r - ∑ i ∈ m.support, m i)),
    ← pow_add, Nat.sub_add_cancel hd]
  ac_rfl

theorem n15_clear_scale_nonzero (φ : R →+* K) (f : MvPolynomial ι R)
    (r : ℕ) (c : R) (z : ι → K) (hr : f.totalDegree ≤ r)
    (hc : φ c ≠ 0) (hz : eval z (MvPolynomial.map φ f) ≠ 0) :
    eval (fun i => φ c * z i) (MvPolynomial.map φ (n15ClearScale f r c)) ≠ 0 := by
  rw [n15_clear_scale_eval φ f r c z hr]
  exact mul_ne_zero (pow_ne_zero _ hc) hz
end Q484.Quant
