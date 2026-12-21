import Q484.OnePlaceFull.SingleWeightedGrid

namespace Q484.OnePlaceFull
open scoped NumberField

theorem n11_grid_weight_iff (F : Type) [Field F] [NumberField F]
    (p : ℕ) (places : Finset (Ideal (𝓞 F))) (w : ℝ) :
    (w ≤ ∑ v ∈ places, (((Ideal.span {(p : ℤ)}).ramificationIdx' v *
      (Ideal.span {(p : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ F : ℝ)) ↔
    w * (Module.finrank ℚ F : ℝ) ≤
      ((∑ v ∈ places, (Ideal.span {(p : ℤ)}).ramificationIdx' v *
        (Ideal.span {(p : ℤ)}).inertiaDeg' v : ℕ) : ℝ) := by
  have h : 0 < (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ F)
  rw [← Finset.sum_div, le_div_iff₀ h, Nat.cast_sum]

theorem n11_grid_weight_witness (F : Type) [Field F] [NumberField F]
    (p : ℕ) (places : Finset (Ideal (𝓞 F))) (D α : ℝ) (hD : 0 < D)
    (mass : D ^ (-α) * (Module.finrank ℚ F : ℝ) ≤
      ((∑ v ∈ places, (Ideal.span {(p : ℤ)}).ramificationIdx' v *
        (Ideal.span {(p : ℤ)}).inertiaDeg' v : ℕ) : ℝ)) :
    places.Nonempty ∧ ∃ w : ℝ, D ^ (-α) ≤ w ∧
      w ≤ ∑ v ∈ places, (((Ideal.span {(p : ℤ)}).ramificationIdx' v *
        (Ideal.span {(p : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ F : ℝ) := by
  have hw := (n11_grid_weight_iff F p places (D ^ (-α))).mpr mass
  refine ⟨?_, D ^ (-α), le_rfl, hw⟩
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hw
  exact (Real.rpow_pos_of_pos hD (-α)).not_ge hw

theorem n11_grid_arch_weight_iff (F : Type) [Field F] [NumberField F]
    (reps : Finset (F →ₐ[ℚ] ℂ)) (radius η : ℝ) :
    radius ^ (-η) * (Module.finrank ℚ F : ℝ) ≤ 2 * (reps.card : ℝ) ↔
    radius ^ (-η) ≤ (2 * (reps.card : ℝ)) / (Module.finrank ℚ F : ℝ) := by
  have h : 0 < (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ F)
  exact (le_div_iff₀ h).symm

end Q484.OnePlaceFull
