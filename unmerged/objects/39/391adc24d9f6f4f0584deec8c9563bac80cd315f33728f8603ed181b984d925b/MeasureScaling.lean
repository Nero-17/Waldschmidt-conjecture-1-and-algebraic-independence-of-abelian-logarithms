import Q484.Quant.Reduction

namespace Q484.Quant
open MvPolynomial
set_option maxHeartbeats 1800000

theorem IntegralMeasure.of_nat_mul {ι M : Type} [NormedField M] [IsUltrametricDist M]
    {z : ι → M} {r c : ℕ} {E : ℝ} (hc : 0 < c) (hE : 0 < E)
    (h : IntegralMeasure (fun i => (c : M) * z i) r E) : IntegralMeasure z r E := by
  classical
  obtain ⟨A,hA,h⟩ := h
  have hc₁ : 1 ≤ (c:ℝ) := by exact_mod_cast hc
  have hcr : 1 ≤ (c:ℝ)^r := one_le_pow₀ hc₁
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B := 1 + Real.log ((c:ℝ)^r) / Real.log 2
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg (Real.log_nonneg hcr) h₂.le)
  refine ⟨A * B^E, by positivity, ?_⟩
  intro q hq hd H hH hcoeff
  let a := fun e : ι →₀ ℕ => q.coeff e * (c : ℤ)^(r - ∑ i ∈ e.support, e i)
  let P : MvPolynomial ι ℤ := ∑ e ∈ q.support, monomial e (a e)
  have hP (e : ι →₀ ℕ) : P.coeff e = a e := by
    by_cases he : e ∈ q.support
    · simp [P,coeff_monomial,he]
    · have hz := not_ne_iff.mp (mt mem_support_iff.mpr he)
      simp [P,coeff_monomial,he,a,hz]
  have hp : P ≠ 0 := by
    intro hz
    apply hq
    ext e
    have he := hP e
    rw [hz,MvPolynomial.coeff_zero] at he
    rw [MvPolynomial.coeff_zero]
    exact (mul_eq_zero.mp he.symm).resolve_right (pow_ne_zero _ (by exact_mod_cast hc.ne'))
  have hdeg : P.totalDegree ≤ r := by
    refine Finset.sup_le fun e he => (le_totalDegree (p := q) ?_).trans hd
    apply mem_support_iff.mpr
    intro hz
    exact mem_support_iff.mp he (by rw [hP]; simp [a,hz])
  have hval : eval (fun i => (c:M)*z i) (MvPolynomial.map (algebraMap ℤ M) P) =
      (c:M)^r * eval z (MvPolynomial.map (algebraMap ℤ M) q) := by
    conv_rhs => rw [MvPolynomial.as_sum q]
    simp only [P,map_sum,MvPolynomial.map_monomial,eval_monomial,Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have he' : (∑ i ∈ e.support, e i) ≤ r := (le_totalDegree he).trans hd
    simp only [a,map_mul,map_pow,map_natCast,Finsupp.prod,mul_pow,Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    rw [show (c:M)^r = (c:M)^(r-∑ i ∈ e.support, e i) * (c:M)^(∑ i ∈ e.support, e i) by
      rw [← pow_add,Nat.sub_add_cancel he']]
    ring
  have hH' : 0 < H := by linarith
  obtain ⟨hpos,hbound⟩ := h P hp hdeg (H*(c:ℝ)^r)
    (hH.trans (le_mul_of_one_le_right hH'.le hcr)) (by
      intro e
      rw [hP]
      simp only [a,Int.cast_mul,Int.cast_pow,Int.cast_natCast,abs_mul,abs_pow, Nat.abs_cast]
      exact mul_le_mul (hcoeff e) (pow_le_pow_right₀ hc₁ (Nat.sub_le _ _)) (by positivity) hH'.le)
  rw [hval,norm_mul] at hpos hbound
  have hnorm : ‖(c:M)^r‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one M c)
  have hle := mul_le_of_le_one_left (norm_nonneg (eval z (MvPolynomial.map (algebraMap ℤ M) q))) hnorm
  refine ⟨hpos.trans_le hle, (neg_le_neg (Real.log_le_log hpos hle)).trans (hbound.trans ?_)⟩
  have hlog : Real.log (H*(c:ℝ)^r) ≤ B * Real.log H := by
    rw [Real.log_mul hH'.ne' (by positivity)]
    unfold B
    rw [add_mul,one_mul]
    apply add_le_add le_rfl
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ h₂).mpr (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by norm_num) hH) (Real.log_nonneg hcr))
  rw [mul_assoc,← Real.mul_rpow hB.le (Real.log_nonneg (by linarith : 1 ≤ H))]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) hcr)) hlog hE.le) hA.le)

#print axioms IntegralMeasure.of_nat_mul
end Q484.Quant
