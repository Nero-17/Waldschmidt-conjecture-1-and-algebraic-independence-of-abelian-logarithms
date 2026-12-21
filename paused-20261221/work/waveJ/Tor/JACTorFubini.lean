import JABTorFubini

namespace Q484.Local

-- Line 866 uses R_s, not necessarily log N.  The same estimate applies
-- with R = log N whenever the scale hypotheses hold.
theorem fwFiniteModelPrescribedPower {I : Type} (s : Finset I) (hs : s.Nonempty)
    (p : I → ℝ → ℝ) (C a t₀ : I → ℝ)
    (hC : ∀ i ∈ s, 0 ≤ C i) (ha : ∀ i ∈ s, 0 < a i)
    (ht₀ : ∀ i ∈ s, 0 < t₀ i)
    (hprob : ∀ i ∈ s, ∀ t : ℝ, 0 < t → p i t ≤ 1)
    (hsmall : ∀ i ∈ s, ∀ t : ℝ, 0 < t → t ≤ t₀ i → p i t ≤ C i * t ^ a i)
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ c R₀ : ℝ, 0 < c ∧ 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      ∀ t : ℝ, 0 < t → t ≤ R ^ (-c) → (∑ i ∈ s, p i t) ≤ R ^ (-A) := by
  obtain ⟨K, ε, hK, he, hp⟩ :=
    fwModelPowerUniform s hs p C a t₀ hC ha ht₀ hprob hsmall
  refine ⟨(A + 1) / ε, max 1 ((s.card : ℝ) * K), by positivity, le_max_left _ _, ?_⟩
  intro R hR t ht hscale
  have h1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hr : 0 < R := zero_lt_one.trans_le h1
  have ht1 : t ≤ 1 := hscale.trans (Real.rpow_le_one_of_one_le_of_nonpos h1
    (neg_nonpos.mpr (by positivity)))
  calc
    _ ≤ ∑ _i ∈ s, K * t ^ ε := Finset.sum_le_sum fun i hi => hp i hi t ht ht1
    _ = ((s.card : ℝ) * K) * t ^ ε := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ R * (R ^ (-((A + 1) / ε))) ^ ε :=
      mul_le_mul ((le_max_right _ _).trans hR) (Real.rpow_le_rpow ht.le hscale he.le)
        (Real.rpow_pos_of_pos ht _).le hr.le
    _ = R ^ (-A) := by
      rw [← Real.rpow_mul hr.le, neg_mul, div_mul_cancel₀ _ he.ne']
      calc
        _ = R ^ (1 : ℝ) * R ^ (-(A + 1)) := by rw [Real.rpow_one]
        _ = R ^ (-A) := by rw [← Real.rpow_add hr]; congr 1; ring

-- Line 920: use the same budget for the threshold 1/N when N ≥ R^c.
theorem fwFiniteModelLogThreshold {I : Type} (s : Finset I) (p : I → ℝ → ℝ)
    (A c R₀ : ℝ)
    (h : ∀ R : ℝ, R₀ ≤ R → ∀ t : ℝ, 0 < t → t ≤ R ^ (-c) →
      (∑ i ∈ s, p i t) ≤ R ^ (-A))
    (N : ℕ) (hn : 1 < (N : ℝ)) (hr : R₀ ≤ Real.log (N : ℝ))
    (hg : Real.log (N : ℝ) ^ c ≤ (N : ℝ)) :
    (∑ i ∈ s, p i (1 / (N : ℝ))) ≤ Real.log (N : ℝ) ^ (-A) := by
  have hlog := Real.log_pos hn
  have hN := zero_lt_one.trans hn
  apply h _ hr _ (by positivity)
  rw [one_div, Real.rpow_neg hlog.le]
  simpa only [one_div] using one_div_le_one_div_of_le (Real.rpow_pos_of_pos hlog c) hg

end Q484.Local
