import JXTorLocal

namespace Q484.Local

-- Lines 866 and 920. Each model may have a different initial scale.
-- The probability bound absorbs that scale before taking finite extrema.
theorem fwModelPowerUniform {I : Type} (s : Finset I) (hs : s.Nonempty)
    (p : I → ℝ → ℝ) (C a t₀ : I → ℝ)
    (hC : ∀ i ∈ s, 0 ≤ C i) (ha : ∀ i ∈ s, 0 < a i)
    (ht₀ : ∀ i ∈ s, 0 < t₀ i)
    (hprob : ∀ i ∈ s, ∀ t : ℝ, 0 < t → p i t ≤ 1)
    (hsmall : ∀ i ∈ s, ∀ t : ℝ, 0 < t → t ≤ t₀ i → p i t ≤ C i * t ^ a i) :
    ∃ K ε : ℝ, 0 < K ∧ 0 < ε ∧
      ∀ i ∈ s, ∀ t : ℝ, 0 < t → t ≤ 1 → p i t ≤ K * t ^ ε := by
  let B := fun i => C i + (t₀ i ^ a i)⁻¹
  have hB : ∀ i ∈ s, 0 < B i := fun i hi =>
    add_pos_of_nonneg_of_pos (hC i hi) (inv_pos.mpr (Real.rpow_pos_of_pos (ht₀ i hi) _))
  refine ⟨s.sup' hs B, s.inf' hs a, ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hs
    exact (hB i hi).trans_le (Finset.le_sup' B hi)
  · obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' hs a
    rw [heq]
    exact ha i hi
  · intro i hi t ht ht1
    refine (fwExtendPower (p i) (C i) (a i) (t₀ i) (hC i hi) (ha i hi).le
      (ht₀ i hi) (hprob i hi) (hsmall i hi) t ht).trans ?_
    exact mul_le_mul (Finset.le_sup' B hi)
      (Real.rpow_le_rpow_of_exponent_ge ht ht1 (Finset.inf'_le a hi))
      (Real.rpow_pos_of_pos ht _).le ((hB i hi).le.trans (Finset.le_sup' B hi))

theorem fwModelPowerThreshold {I : Type} (s : Finset I) (p : I → ℝ → ℝ)
    (h : ∃ K ε : ℝ, 0 < K ∧ 0 < ε ∧
      ∀ i ∈ s, ∀ t : ℝ, 0 < t → t ≤ 1 → p i t ≤ K * t ^ ε) :
    ∃ K ε : ℝ, 0 < K ∧ 0 < ε ∧
      ∀ i ∈ s, ∀ N : ℕ, 0 < N → p i (1 / (N : ℝ)) ≤ K * (N : ℝ) ^ (-ε) := by
  obtain ⟨K, ε, hK, he, hp⟩ := h
  refine ⟨K, ε, hK, he, ?_⟩
  intro i hi N hN
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_le_of_lt hN)
  have ht : 1 / (N : ℝ) ≤ 1 := (div_le_iff₀ (by positivity : (0 : ℝ) < N)).2
    (by simpa using hn)
  simpa only [one_div, Real.inv_rpow (Nat.cast_nonneg N), Real.rpow_neg (Nat.cast_nonneg N)]
    using hp i hi (1 / (N : ℝ)) (by positivity) ht

end Q484.Local
