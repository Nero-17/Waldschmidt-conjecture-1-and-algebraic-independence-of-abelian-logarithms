import Q484.QuantFull.UniformFieldMeasure

namespace Q484.QuantTheta
open Q484.Quant MvPolynomial

/-- One constant for every degree pair under the same norm degree budget. -/
theorem uniformNormDegreeBudget {ι M : Type} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [NormedField M] [CharZero M] [IsUltrametricDist M]
    [IsAlgClosed M] {z : ι → M} {N : ℕ} {E : ℝ}
    (measure : IntegralMeasure z N E) (hE : 0 < E) :
    ∃ A : ℝ, 0 < A ∧ ∀ d r : ℕ, 0 < d → 0 < r → d * r ≤ N →
      ∀ {K : Type} [Field K] [NumberField K] (σ : K →+* M), Module.finrank ℚ K ≤ d →
      ∀ (f : MvPolynomial ι K) (H : ℝ), f ≠ 0 → f.totalDegree ≤ r → 2 ≤ H →
        (∀ m ∈ f.support, WeilHeightLE (f.coeff m) H d) →
        0 < ‖eval z (MvPolynomial.map σ f)‖ ∧
        -Real.log ‖eval z (MvPolynomial.map σ f)‖ ≤ (2 : ℝ) ^ (A * Real.log H ^ E) := by
  classical
  have each (d : ℕ) : UniformFieldMeasure z (N / d) d E := by
    apply uniformFieldMeasure
    apply IntegralMeasure.toField _ hE
    obtain ⟨c, hc, bound⟩ := measure
    exact ⟨c, hc, fun q hq hd => bound q hq (hd.trans (Nat.mul_div_le N d))⟩
  unfold UniformFieldMeasure at each
  choose c hc bound using each
  refine ⟨∑ i ∈ Finset.range (N + 1), c i, ?_, ?_⟩
  · exact Finset.sum_pos (fun i _ => hc i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  intro d r hd hr hN K _ _ σ hK f H hf hdeg hH hw
  have hdN : d ≤ N := (Nat.le_mul_of_pos_right d hr).trans hN
  have hrd : r ≤ N / d := (Nat.le_div_iff_mul_le hd).mpr (by rwa [Nat.mul_comm])
  obtain ⟨hn, hb⟩ := bound d σ hK f H hf (hdeg.trans hrd) hH hw
  refine ⟨hn, hb.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)⟩
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := c) (fun i _ => (hc i).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hdN)))
    (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)

end Q484.QuantTheta
