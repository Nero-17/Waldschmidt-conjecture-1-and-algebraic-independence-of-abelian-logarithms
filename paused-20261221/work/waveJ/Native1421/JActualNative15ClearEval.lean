import JActualNative15ClearCoeff
namespace Q484.Quant
open MvPolynomial
variable {ι M : Type} [CommRing M]

theorem native15Clear_eval (c r : ℕ) (q : MvPolynomial ι ℤ) (hd : q.totalDegree ≤ r)
    (z : ι → M) :
    eval (fun i => (c:M)*z i) (MvPolynomial.map (algebraMap ℤ M) (native15Clear c r q)) =
      (c:M)^r * eval z (MvPolynomial.map (algebraMap ℤ M) q) := by
  classical
  conv_rhs => rw [MvPolynomial.as_sum q]
  simp only [native15Clear,map_sum,MvPolynomial.map_monomial,eval_monomial,Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have he' : (∑ i ∈ e.support, e i) ≤ r := (le_totalDegree he).trans hd
  simp only [map_mul,map_pow,map_natCast,Finsupp.prod,mul_pow,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [show (c:M)^r = (c:M)^(r-∑ i ∈ e.support, e i) * (c:M)^(∑ i ∈ e.support, e i) by
    rw [← pow_add,Nat.sub_add_cancel he']]
  ring

theorem native15Clear_eval_additive {A : Type} [AddCommGroup A]
    (log : A →+ (ι → M)) (x : A) (c r : ℕ)
    (q : MvPolynomial ι ℤ) (hd : q.totalDegree ≤ r) :
    eval (log (c • x)) (MvPolynomial.map (algebraMap ℤ M) (native15Clear c r q)) =
      (c:M)^r * eval (log x) (MvPolynomial.map (algebraMap ℤ M) q) := by
  have h : log (c • x) = fun i => (c:M) * log x i := by
    rw [map_nsmul]
    funext i
    simp only [Pi.smul_apply, nsmul_eq_mul]
  rw [h]
  exact native15Clear_eval c r q hd (log x)

#print axioms native15Clear_eval_additive
end Q484.Quant
