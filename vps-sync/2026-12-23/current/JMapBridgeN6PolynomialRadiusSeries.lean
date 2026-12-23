import JMapBridgeN6JetThreeBoundaryFromSeries

namespace Q484.Arch

-- N6Jet: use this at n6PaperRoundedJetOperator for reprP and reprQ,
-- substituting the actual chart polynomials P,Q and their common radius.
-- The chart construction and the boundary error estimates remain upstream.
theorem n6PolynomialRadiusSeries {d : ℕ} (P : MvPolynomial (Fin d) ℂ) (rad : ℝ) :
    N6JetRadiusSeries rad (fun j => P.coeff (Finsupp.equivFunOnFinite.symm j))
      (fun z => MvPolynomial.eval (fun i => (rad : ℂ) * z i) P) := by
  classical
  let e : (Fin d →₀ ℕ) ≃ (Fin d → ℕ) := Finsupp.equivFunOnFinite
  constructor
  · apply e.summable_iff.mp
    refine (hasSum_sum_of_ne_finset_zero (s := P.support) ?_).summable
    intro j hj
    change ‖P.coeff (e.symm (e j)) * (rad : ℂ) ^ (∑ i, e j i)‖ = 0
    rw [e.symm_apply_apply, MvPolynomial.notMem_support_iff.mp hj, zero_mul, norm_zero]
  · intro z _
    apply e.hasSum_iff.mp
    have eval : MvPolynomial.eval (fun i => (rad : ℂ) * z i) P =
        ∑ j ∈ P.support, P.coeff (e.symm (e j)) * (rad : ℂ) ^ (∑ i, e j i) *
          ∏ i, z i ^ e j i := by
      rw [MvPolynomial.eval_eq']
      apply Finset.sum_congr rfl
      intro j _
      rw [e.symm_apply_apply]
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc]
      <;> rfl
    change HasSum (fun j : Fin d →₀ ℕ =>
      P.coeff (e.symm (e j)) * (rad : ℂ) ^ (∑ i, e j i) * (∏ i, z i ^ e j i))
      (MvPolynomial.eval (fun i => (rad : ℂ) * z i) P)
    rw [eval]
    apply hasSum_sum_of_ne_finset_zero (s := P.support)
    intro j hj
    change P.coeff (e.symm (e j)) * (rad : ℂ) ^ (∑ i, e j i) *
      (∏ i, z i ^ e j i) = 0
    rw [e.symm_apply_apply, MvPolynomial.notMem_support_iff.mp hj, zero_mul, zero_mul]

#print axioms n6PolynomialRadiusSeries
end Q484.Arch
