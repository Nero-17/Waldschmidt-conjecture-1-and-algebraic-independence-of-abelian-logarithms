import Q484.HeightFull.RankStopMilneSample

namespace Q484.HeightFull

theorem rankStopBudget (r₀ : ℕ) :
    ∃ z E c₁ : ℝ, 41 ≤ z ∧ 2*(2*(z+1)+1) ≤ E ∧
    ((2*(2*r₀+65):ℕ):ℝ) ≤ c₁ ∧ 10*c₁ ≤ z ∧ 0 ≤ (368:ℝ) ∧
    49 ≤ (49:ℝ) ∧ 45 ≤ (508:ℝ) ∧ 508+1+2 ≤ z ∧
    (let w := max 157 (⌈(49:ℝ)⌉₊+1) + 7
     ((w+w+50+130:ℕ):ℝ) ≤ 508) ∧
    ((max 157 (⌈(49:ℝ)⌉₊+1) + 7 +154+50:ℕ):ℝ) ≤ 368 ∧ (1:ℝ) ≤ 1 := by
  let c₁ : ℝ := ((2*(2*r₀+65):ℕ):ℝ)
  let z : ℝ := max 511 (10*c₁)
  have hz : 511 ≤ z := le_max_left _ _
  refine ⟨z,2*(2*(z+1)+1),c₁,le_trans (by norm_num) hz,le_rfl,le_rfl,
    le_max_right _ _,by norm_num,le_rfl,by norm_num,le_trans (by norm_num) hz,?_,?_,le_rfl⟩
  · norm_num [max_def]
  · norm_num [max_def]

theorem rankStopBudgetWave (r₀ : ℕ) :
    ∃ z E c₁ : ℝ, 41 ≤ z ∧ 2*(2*(z+1)+1) ≤ E ∧
    ((2*(2*r₀+65):ℕ):ℝ) ≤ c₁ ∧ 10*c₁ ≤ z ∧ 0 ≤ (368:ℝ) ∧
    49 ≤ (50:ℝ) ∧ 45 ≤ (508:ℝ) ∧ 508+1+2 ≤ z ∧
    (let w := max 157 (⌈(50:ℝ)⌉₊+1) + 7
     ((w+w+50+130:ℕ):ℝ) ≤ 508) ∧
    ((max 157 (⌈(50:ℝ)⌉₊+1) + 7 +154+50:ℕ):ℝ) ≤ 368 ∧ (1:ℝ) ≤ 1 := by
  let c₁ : ℝ := ((2*(2*r₀+65):ℕ):ℝ)
  let z : ℝ := max 511 (10*c₁)
  have hz : 511 ≤ z := le_max_left _ _
  refine ⟨z,2*(2*(z+1)+1),c₁,le_trans (by norm_num) hz,le_rfl,le_rfl,
    le_max_right _ _,by norm_num,by norm_num,by norm_num,le_trans (by norm_num) hz,?_,?_,le_rfl⟩
  · norm_num [max_def]
  · norm_num [max_def]

#print axioms rankStopBudgetWave
#print axioms rankStopBudget
end Q484.HeightFull

