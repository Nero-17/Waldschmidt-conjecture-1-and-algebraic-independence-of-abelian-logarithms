import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Q484.Unnumbered
open Filter

theorem shrink_budget {D η shift x y C index : ℝ}
    (hd : 0 < D) (hx : 0 ≤ x) (hy : y ≤ C * x)
    (hc : C ≤ D ^ (η / 2)) (h : D ^ (η + shift) * x ≤ index) :
    D ^ (η / 2 + shift) * y ≤ index := by
  calc
    _ ≤ D ^ (η / 2 + shift) * (D ^ (η / 2) * x) :=
      mul_le_mul_of_nonneg_left (hy.trans (mul_le_mul_of_nonneg_right hc hx))
        (Real.rpow_nonneg hd.le _)
    _ = D ^ (η + shift) * x := by
      rw [← mul_assoc, ← Real.rpow_add hd]
      congr 2
      ring
    _ ≤ _ := h

/-- The threshold is independent of the level, the subspace, the shift,
the chosen basis and the subgroup index. -/
theorem uniform_budget {η : ℝ} (hη : 0 < η) (C : ℝ) :
    0 < η / 2 ∧ ∀ᶠ D : ℝ in atTop, ∀ {ι : Type} (cost : ι → ℝ)
      (volume shift index : ℝ), 0 ≤ volume → (∀ i, 0 ≤ cost i) →
      (∀ i, volume ≤ C * cost i) → (∃ i, cost i ≤ C * volume) →
      ((∃ i, D ^ (η + shift) * cost i ≤ index) →
        D ^ (η / 2 + shift) * volume ≤ index) ∧
      (D ^ (η + shift) * volume ≤ index →
        ∃ i, D ^ (η / 2 + shift) * cost i ≤ index) := by
  have hp : 0 < η / 2 := half_pos hη
  refine ⟨hp, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop hp).eventually (eventually_ge_atTop C)] with D hd hc
  intro ι cost volume shift index hv hn hu hl
  constructor
  · rintro ⟨i, hi⟩
    exact shrink_budget hd (hn i) (hu i) hc hi
  · intro hi
    obtain ⟨i, h⟩ := hl
    exact ⟨i, shrink_budget hd hv h hc hi⟩

#print axioms uniform_budget
end Q484.Unnumbered
