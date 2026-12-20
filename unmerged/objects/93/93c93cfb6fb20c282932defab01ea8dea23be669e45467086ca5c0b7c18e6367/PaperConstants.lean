import Q484.QuantFull.HeightAnalytic

namespace Q484.QuantTheta

noncomputable def paperZ (k : ℕ) (u b zMin : ℝ) :=
  max (max 41 (10*((2*(k+65):ℕ):ℝ))) (max zMin (max (u+3) (b+5)))

noncomputable def paperE (z accuracy EMin : ℝ) :=
  max (2*(2*(z+1)+1)) (max accuracy EMin)

noncomputable def paperC (E₀ accuracy cGrid CMin : ℝ) :=
  max 0 (max CMin (max (E₀+3) accuracy + 4 + cGrid))

theorem paperAfter (z b accuracy EMin gridMin CMin : ℝ) :
    let E₀ := paperE z accuracy EMin
    let cGrid := max (b+2) gridMin
    let C₀ := paperC E₀ accuracy cGrid CMin
    2*(2*(z+1)+1) ≤ E₀ ∧ 0 ≤ C₀ ∧ b+2 ≤ cGrid ∧
    EMin ≤ E₀ ∧ gridMin ≤ cGrid ∧ CMin ≤ C₀ ∧ accuracy ≤ E₀ ∧
    max (E₀+3) accuracy + 4 + cGrid ≤ C₀ := by
  exact ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _,
    (le_max_right _ _).trans (le_max_right _ _), le_max_right _ _,
    (le_max_left _ _).trans (le_max_right _ _), (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

theorem paperBefore (k : ℕ) (uMin tMin bMin zMin : ℝ) :
    let u := max 46 uMin
    let T₁ := max 49 tMin
    let b := max 43 bMin
    let z := paperZ k u b zMin
    41 ≤ z ∧ 10*((2*(k+65):ℕ):ℝ) ≤ z ∧ 49 ≤ T₁ ∧ 46 ≤ u ∧ u+3 ≤ z ∧
    43 ≤ b ∧ b+5 ≤ z ∧ uMin ≤ u ∧ tMin ≤ T₁ ∧ bMin ≤ b ∧ zMin ≤ z := by
  exact ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
    le_max_left _ _, le_max_left _ _,
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _), le_max_left _ _,
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
    le_max_right _ _, le_max_right _ _, le_max_right _ _, (le_max_left _ _).trans (le_max_right _ _)⟩

theorem paperConstants (k : ℕ) (uMin tMin bMin zMin : ℝ) :
    ∃ u T₁ b z : ℝ, 41 ≤ z ∧ 10*((2*(k+65):ℕ):ℝ) ≤ z ∧ 49 ≤ T₁ ∧ 46 ≤ u ∧ u+3 ≤ z ∧
      43 ≤ b ∧ b+5 ≤ z ∧ uMin ≤ u ∧ tMin ≤ T₁ ∧ bMin ≤ b ∧ zMin ≤ z ∧
    ∀ accuracy EMin gridMin CMin : ℝ, ∃ E₀ cGrid C₀ : ℝ,
      2*(2*(z+1)+1) ≤ E₀ ∧ 0 ≤ C₀ ∧ b+2 ≤ cGrid ∧
      EMin ≤ E₀ ∧ gridMin ≤ cGrid ∧ CMin ≤ C₀ ∧ accuracy ≤ E₀ ∧
      max (E₀+3) accuracy + 4 + cGrid ≤ C₀ := by
  obtain ⟨hz,hk,ht,hu,huz,hb,hbz,hu',ht',hb',hz'⟩ := paperBefore k uMin tMin bMin zMin
  refine ⟨_,_,_,_,hz,hk,ht,hu,huz,hb,hbz,hu',ht',hb',hz',?_⟩
  intro accuracy EMin gridMin CMin
  exact ⟨_,_,_,paperAfter _ _ accuracy EMin gridMin CMin⟩

end Q484.QuantTheta
