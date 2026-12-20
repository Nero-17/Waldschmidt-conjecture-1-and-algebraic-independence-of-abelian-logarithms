import Q484.Charts25.CutoffBounds

namespace Q484.PositiveSection

/-- The common constant precedes even the choices of scale and degree.
The two bounds refer to the same section. -/
theorem cutoff_merge_section_constants {n : ℕ} {S X : Type}
    (A B D E : ℝ) :
    ∃ Y : ℝ, 0 < Y ∧
    ∀ (η : ℝ) (M g c : ℕ), 0 < η →
    ∀ (m : Fin n → ℤ) (L : ℝ), 1 ≤ L → (∀ k, ‖(m k : ℂ)‖ ≤ L) →
    ∀ (size error : (Fin n → ℤ) → S → X → ℝ) (frameNorm : X → ℝ),
    (∃ s : S,
      (∀ x, size m s x ≤ A * (M : ℝ)^g * Real.exp (D * L * (η ^ c)⁻¹) * (1 + η⁻¹)) ∧
      ∀ x, 4 * η ≤ frameNorm x →
        error m s x ≤ B * (M : ℝ)^g * Real.exp (E * L * (η ^ c)⁻¹) * η⁻¹ * (1/2 : ℝ)^M) →
    ∃ s : S,
      (∀ x, size m s x ≤ Y * (M : ℝ)^g * Real.exp (Y * L * (η ^ c)⁻¹) * (1 + η⁻¹)) ∧
      ∀ x, 4 * η ≤ frameNorm x →
        error m s x ≤ Y * (M : ℝ)^g * Real.exp (Y * L * (η ^ c)⁻¹) * η⁻¹ * (1/2 : ℝ)^M := by
  let Y := max 1 (max (max A B) (max D E))
  have hY : 1 ≤ Y := le_max_left _ _
  have hab : max A B ≤ Y := (le_max_left _ (max D E)).trans (le_max_right _ _)
  have hde : max D E ≤ Y := (le_max_right (max A B) _).trans (le_max_right _ _)
  refine ⟨Y, lt_of_lt_of_le zero_lt_one hY, ?_⟩
  intro η M g c hη m L hL _ size error frameNorm h
  obtain ⟨s, hs, he⟩ := h
  have hL' : 0 ≤ L := zero_le_one.trans hL
  have hY' : 0 ≤ Y := zero_le_one.trans hY
  have bound (a d : ℝ) (hay : a ≤ Y) (hdy : d ≤ Y) :
      a * (M : ℝ)^g * Real.exp (d * L * (η ^ c)⁻¹) ≤
      Y * (M : ℝ)^g * Real.exp (Y * L * (η ^ c)⁻¹) := by
    exact mul_le_mul (mul_le_mul_of_nonneg_right hay (by positivity))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hdy hL') (by positivity)))
      (Real.exp_pos _).le (by positivity)
  refine ⟨s, fun x => (hs x).trans ?_, fun x hx => (he x hx).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (bound A D ((le_max_left _ _).trans hab) ((le_max_left _ _).trans hde)) (by positivity)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (bound B E ((le_max_right _ _).trans hab) ((le_max_right _ _).trans hde))
      (by positivity)) (by positivity)

end Q484.PositiveSection
