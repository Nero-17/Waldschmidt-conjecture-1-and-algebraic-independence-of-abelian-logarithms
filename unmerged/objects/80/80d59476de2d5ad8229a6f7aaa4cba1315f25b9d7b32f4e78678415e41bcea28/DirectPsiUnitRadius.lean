import Q484.SignedFull.DirectPsiH

namespace Q484.Signed.Direct

theorem psiUnitRadius {F : Type} [Field F] (φ : F →+* ℂ) (u : PowerSeries F)
    (hu : PowerSeries.constantCoeff u = 1)
    (hr : ∃ r : ℝ, 0 < r ∧ Summable (fun h : ℕ => ‖φ (PowerSeries.coeff h u)‖ * r^h)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ h : ℕ, ‖φ (PowerSeries.coeff h u)‖ ≤ B^h := by
  obtain ⟨r,hr,hs⟩ := hr
  let A := max 1 (∑' h : ℕ, ‖φ (PowerSeries.coeff h u)‖ * r^h)
  have ha : 1 ≤ A := le_max_left _ _
  refine ⟨max 1 (A/r), le_max_left _ _, fun h => ?_⟩
  cases h with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff,hu]
  | succ h =>
    have he : ‖φ (PowerSeries.coeff (h+1) u)‖ * r^(h+1) ≤ A :=
      (hs.le_tsum (h+1) (fun i _ => by positivity)).trans (le_max_right _ _)
    refine le_trans ?_ (pow_le_pow_left₀ (div_nonneg (zero_le_one.trans ha) hr.le)
      (le_max_right 1 (A/r)) (h+1))
    rw [div_pow,le_div_iff₀ (pow_pos hr _)]
    exact he.trans (le_self_pow₀ ha (Nat.succ_ne_zero _))

#print axioms psiUnitRadius
end Q484.Signed.Direct
