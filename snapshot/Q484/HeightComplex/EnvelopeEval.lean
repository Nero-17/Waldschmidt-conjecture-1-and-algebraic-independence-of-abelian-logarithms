import Q484.HeightComplex.Envelope

namespace Q484.Height
open MvPolynomial

theorem gaussianDyadic_eval_map {K F σ L : Type*} [Field K] [Field F] [Algebra K F]
    [NormedField L] (q : MvPolynomial σ K) (ψ : F →+* L) (z : σ → L)
    {H W : ℝ} (hW : 1 ≤ W) (hz : ∀ j, ‖z j‖ ≤ W)
    (ha : ∀ e, ‖ψ ((MvPolynomial.map (algebraMap K F) q).coeff e)‖ ≤ Real.exp H) :
    ‖eval z (MvPolynomial.map ψ (MvPolynomial.map (algebraMap K F) q))‖ ≤
      (q.support.card : ℝ) * Real.exp H * W ^ q.totalDegree := by
  classical
  simp only [MvPolynomial.coeff_map] at ha
  conv_lhs => rw [MvPolynomial.as_sum q]
  simp only [map_sum, MvPolynomial.map_monomial, MvPolynomial.eval_monomial]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _e ∈ q.support, Real.exp H * W ^ q.totalDegree := by
      refine Finset.sum_le_sum fun e he => ?_
      rw [norm_mul]
      refine mul_le_mul (ha e) ?_ (norm_nonneg _) (Real.exp_pos _).le
      have hd : (∑ j ∈ e.support, e j) ≤ q.totalDegree := le_totalDegree he
      refine le_trans ?_ (pow_le_pow_right₀ hW hd)
      simp only [Finsupp.prod, norm_prod, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hz j) _
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

end Q484.Height
