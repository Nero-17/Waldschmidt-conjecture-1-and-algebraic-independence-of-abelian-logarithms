import Q484.Spectral.GridUniformCost
namespace Q484.Spectral
open Filter Topology Real
open scoped Classical

theorem n50_recovery120 (r : ℕ) (l u T : ℝ) (hl : 0 ≤ l) (hu : 0 ≤ u) (ht : 0 ≤ T) :
    (∀ R, Fintype.card (GridProfile r R l u) ≤ (R^3+1)^(3*R^r)) ∧
    Tendsto (fun R : ℕ => T * (log (Fintype.card (GridProfile r R l u)) / log 2) /
      (R : ℝ)^(r+2)) atTop (𝓝 0) := by
  have count (R : ℕ) : Fintype.card (GridProfile r R l u) ≤ (R^3+1)^(3*R^r) := by
    unfold GridProfile
    rw [Fintype.card_coe]
    exact sweepProfileCount _ R r (by simp) (by simp)
  refine ⟨count, ?_⟩
  have upper : Tendsto (fun R : ℕ => T * (log (((R : ℝ)^3+1)^(3*R^r)) / log 2) /
      (R : ℝ)^(r+2)) atTop (𝓝 0) := by
    have h := ((sweep_patterns_negligible r).div_const (log 2)).const_mul T
    simp only [zero_div, mul_zero] at h
    convert h using 1
    ext R
    ring
  have pos (R : ℕ) : (1:ℝ) ≤ Fintype.card (GridProfile r R l u) := by
    obtain ⟨p,hp⟩ := sweepProfiles_nonempty (C := Fin r → Fin R) (I := Fin (R^3)) hl hu
    letI : Nonempty (GridProfile r R l u) := ⟨⟨p,hp⟩⟩
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := GridProfile r R l u))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper ?_ ?_
  · intro R
    exact div_nonneg (mul_nonneg ht (div_nonneg (log_nonneg (pos R))
      (log_nonneg (by norm_num)))) (by positivity)
  · intro R
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ ht
    apply div_le_div_of_nonneg_right _ (log_nonneg (by norm_num))
    apply Real.log_le_log (zero_lt_one.trans_le (pos R))
    exact_mod_cast count R
#print axioms n50_recovery120
end Q484.Spectral
