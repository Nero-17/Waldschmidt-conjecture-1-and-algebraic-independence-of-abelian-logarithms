import Q484.HeightFull.MarkedOrbitModelAt
namespace Q484.HeightFull

theorem markedWindowLower (T : ℝ) :
    3 ≤ max 157 (⌈T⌉₊ + 1) + 7 := by
  omega

theorem markedWindowBudgets (T c₁ : ℝ) (r : ℕ)
    (hc : ((2*(2*r+65):ℕ):ℝ) ≤ c₁) :
    ∃ (w : ℕ) (u C₀ z E : ℝ),
      w = max 157 (⌈T⌉₊ + 1) + 7 ∧ 3 ≤ w ∧
      ((w+w+50+130:ℕ):ℝ) ≤ u ∧ 45 ≤ u ∧
      ((w+154+50:ℕ):ℝ) ≤ C₀ ∧ 0 ≤ C₀ ∧
      41 ≤ z ∧ 10*c₁ ≤ z ∧ u+1+2 ≤ z ∧
      2*(2*(z+1)+1) ≤ E := by
  let w := max 157 (⌈T⌉₊ + 1) + 7
  let u : ℝ := ((w+w+50+130:ℕ):ℝ)
  let C₀ : ℝ := ((w+154+50:ℕ):ℝ)
  let z := max (10*c₁) (u+1+2)
  have hu : 45 ≤ u := by
    unfold u
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) w]
  have hz : u+1+2 ≤ z := le_max_right _ _
  exact ⟨w,u,C₀,z,2*(2*(z+1)+1),rfl,markedWindowLower T,le_rfl,hu,le_rfl,
    by unfold C₀; positivity, by linarith,le_max_left _ _,hz,le_rfl⟩

#print axioms markedWindowLower
#print axioms markedWindowBudgets
end Q484.HeightFull
