import Mathlib
open MvPolynomial
namespace Q484.Height.SegreChart
variable {ι K S : Type} [CommSemiring K] [CommSemiring S]
variable (f g : MvPolynomial ι K →+* S) (u : S)
    (hc : ∀ r : K, f (C r) = g (C r)) (hx : ∀ j : ι, f (X j) * u = g (X j))
include hc hx in
theorem monomial_scale_hom (d : ι →₀ ℕ) (r : K) :
    f (monomial d r) * u ^ d.degree = g (monomial d r) := by
  classical
  rw [monomial_eq, map_mul, map_mul, hc, mul_assoc]
  simp only [Finsupp.prod, map_prod, map_pow]
  have hdegree : d.degree = ∑ j ∈ d.support, d j := rfl
  rw [hdegree]
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply congrArg (g (C r) * ·)
  refine Finset.prod_congr rfl ?_
  intro j _
  rw [← mul_pow, hx]
include hc hx in
theorem homogeneous_scale_hom (p : MvPolynomial ι K) {n : ℕ}
    (hp : p.IsHomogeneous n) : f p * u ^ n = g p := by
  classical
  have hs : p = ∑ d ∈ p.support, monomial d (p.coeff d) := p.as_sum
  calc
    f p * u ^ n = f (∑ d ∈ p.support, monomial d (p.coeff d)) * u ^ n :=
      congrArg (fun q => f q * u ^ n) hs
    _ = g (∑ d ∈ p.support, monomial d (p.coeff d)) := by
      rw [map_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro d hd
      have hw := hp (MvPolynomial.mem_support_iff.mp hd)
      have he : d.degree = n := by
        change (∑ j ∈ d.support, d j) = n
        simpa [Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum] using hw
      rw [← he]
      exact monomial_scale_hom f g u hc hx d (p.coeff d)
    _ = g p := congrArg g hs.symm
end Q484.Height.SegreChart
