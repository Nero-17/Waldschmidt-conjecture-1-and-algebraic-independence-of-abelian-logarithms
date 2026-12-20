import Q484.Unnumbered.AppBTotalTailN7
namespace Q484.Unnumbered
theorem appBMergeErrorsN7 {E : ℕ} {A B W : ℝ}
    (hE : 0 < E)
    (first : ∃ a : ℤ, |A - B - (2 : ℝ)^(20*E) * a| ≤ (2 : ℝ)^(-(21*(E : ℤ))))
    (second : ∃ b : ℤ, |B - W - (2 : ℝ)^(20*E) * b| ≤ (2 : ℝ)^(-(21*(E : ℤ)))) :
    ∃ c : ℤ, |A - W - (2 : ℝ)^(20*E) * c| ≤ (2 : ℝ)^(-(20*(E : ℤ))) := by
  obtain ⟨a, ha⟩ := first
  obtain ⟨b, hb⟩ := second
  refine ⟨a + b, ?_⟩
  rw [Int.cast_add]
  have split : A - W - (2 : ℝ)^(20*E) * ((a : ℝ) + b) =
      (A - B - (2 : ℝ)^(20*E) * a) + (B - W - (2 : ℝ)^(20*E) * b) := by ring
  rw [split]
  refine (abs_add_le _ _).trans ((add_le_add ha hb).trans ?_)
  calc
    _ = (2 : ℝ)^(-(21*(E : ℤ)) + 1) := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      ring
    _ ≤ (2 : ℝ)^(-(20*(E : ℤ))) := zpow_le_zpow_right₀ (by norm_num) (by omega)
#print axioms appBMergeErrorsN7
end Q484.Unnumbered
