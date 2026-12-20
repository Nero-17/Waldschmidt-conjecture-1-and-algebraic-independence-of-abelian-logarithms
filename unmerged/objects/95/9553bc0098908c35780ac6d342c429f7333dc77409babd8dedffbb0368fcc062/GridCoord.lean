import Q484.Scales.Absorption

namespace Q484.QuantTheta
open Filter Q484.Scales

theorem gridCoordReal {m deg : ℕ → ℕ} (scale : PaperScale m deg) (α cGrid : ℝ) :
    ∀ᶠ j in atTop, ∀ i : Fin (⌊precision α (m j) (deg j) * smoothR (m j)^cGrid⌋₊ + 1),
      |((i.val : ℤ) : ℝ)| ≤ (m j : ℝ)^2 := by
  filter_upwards [scale.precision_square α cGrid] with j hj
  intro i
  have hi := Nat.le_of_lt_succ i.isLt
  have h : i.val ≤ (m j)^2 := by
    refine hi.trans ?_
    exact Nat.floor_le_of_le (by push_cast; exact hj)
  rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast h

theorem gridCoord {m deg : ℕ → ℕ} (scale : PaperScale m deg) (α : ℝ) (cGrid : ℕ) :
    ∀ᶠ j in atTop, ∀ i : Fin (⌊precision α (m j) (deg j) * smoothR (m j)^cGrid⌋₊ + 1),
      |((i.val : ℤ) : ℝ)| ≤ (m j : ℝ)^2 := by
  simpa only [Real.rpow_natCast] using gridCoordReal scale α (cGrid : ℝ)

#print axioms gridCoordReal
#print axioms gridCoord
end Q484.QuantTheta
