import Q484.HeightFull.MarkedOrbitModelAt
namespace Q484.HeightFull

theorem markedWindowLower (T : ℝ) :
    3 ≤ max 157 (⌈T⌉₊ + 1) + 7 :=

theorem markedWindowBudgets (T c₁ : ℝ) (r : ℕ)
    (hc : ((2*(2*r+65):ℕ):ℝ) ≤ c₁) :
    ∃ (w : ℕ) (u C₀ z E : ℝ),
      w = max 157 (⌈T⌉₊ + 1) + 7 ∧ 3 ≤ w ∧
      ((w+w+50+130:ℕ):ℝ) ≤ u ∧ 45 ≤ u ∧
      ((w+154+50:ℕ):ℝ) ≤ C₀ ∧ 0 ≤ C₀ ∧
      41 ≤ z ∧ 10*c₁ ≤ z ∧ u+1+2 ≤ z ∧
      2*(2*(z+1)+1) ≤ E :=

end Q484.HeightFull

