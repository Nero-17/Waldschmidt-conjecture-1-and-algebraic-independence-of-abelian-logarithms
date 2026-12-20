import Q484.Signed.SigmaProduct

namespace Q484.Height
open PowerSeries Q484.Signed

private theorem rankTaylorValue {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {S : PowerSeries ℂ} (hs : ∀ n, coeff n S = iteratedDeriv n f 0 / n.factorial)
    (z : ℂ) : SeriesValue z S (f z) := by
  have h := Complex.hasSum_taylorSeries_on_ball
    (hf.differentiableOn (s := Metric.ball (0 : ℂ) (‖z‖ + 1)))
    (show z ∈ Metric.ball (0 : ℂ) (‖z‖ + 1) by simp [Metric.mem_ball])
  have ht : HasSum (fun n => coeff n S * z ^ n) (f z) := by
    simpa only [hs, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  exact ⟨ht,ht.summable.norm⟩

private theorem rankTaylorDeriv {f : ℂ → ℂ} {S : PowerSeries ℂ}
    (hs : ∀ n, coeff n S = iteratedDeriv n f 0 / n.factorial) (n : ℕ) :
    coeff n (derivative S) = iteratedDeriv n (deriv f) 0 / n.factorial := by
  rw [coeff_derivative,hs,iteratedDeriv_succ',Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one]
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp

theorem rank_analytic_entire (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (odd : ∀ z, f (-z) = -f z) (unit : deriv f 0 = 1) :
    ∃ g : PowerSeries ℂ, constantCoeff g = 1 ∧ constantCoeff (derivative g) = 0 ∧
      (∀ z, SeriesValue z (X*g) (f z)) ∧
      (∀ z, SeriesValue z (derivative (X*g)) (deriv f z)) ∧
      ∀ z, SeriesValue z (derivative (derivative (X*g))) (deriv (deriv f) z) := by
  have hd : Differentiable ℂ (deriv f) := fun z => (hf.analyticAt z).deriv.differentiableAt
  have hdd : Differentiable ℂ (deriv (deriv f)) := fun z => (hd.analyticAt z).deriv.differentiableAt
  have evenD (z : ℂ) : deriv f (-z) = deriv f z := by
    have e := ((hf (-z)).hasDerivAt.comp z (hasDerivAt_id' z).neg).unique
      ((hf z).hasDerivAt.neg.congr_of_eventuallyEq (Filter.Eventually.of_forall odd))
    simpa using e
  have hzero : f 0 = 0 := by
    have e := odd 0
    rw [neg_zero] at e
    linear_combination e / 2
  have htwo : deriv (deriv f) 0 = 0 := by
    have e := ((hd (-(0 : ℂ))).hasDerivAt.comp 0 (hasDerivAt_id' (0 : ℂ)).neg).unique
      ((hd 0).hasDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall evenD))
    simp only [neg_zero,mul_neg,mul_one] at e
    linear_combination -e / 2
  let g : PowerSeries ℂ := PowerSeries.mk fun n => iteratedDeriv (n+1) f 0 / (n+1).factorial
  have hs (n : ℕ) : coeff n (X*g) = iteratedDeriv n f 0 / n.factorial := by
    cases n with
    | zero => simp [hzero]
    | succ n => simp only [coeff_succ_X_mul,g,coeff_mk]
  refine ⟨g,?_,?_,rankTaylorValue hf hs,rankTaylorValue hd (rankTaylorDeriv hs),
    rankTaylorValue hdd (rankTaylorDeriv (rankTaylorDeriv hs))⟩
  · rw [← coeff_zero_eq_constantCoeff_apply]
    simp [g,iteratedDeriv_succ',unit]
  · rw [← coeff_zero_eq_constantCoeff_apply,coeff_derivative]
    simp [g,iteratedDeriv_succ',htwo]

#print axioms rank_analytic_entire
end Q484.Height
