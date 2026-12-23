import Q484.Katz.Entry77CurveFamily26

namespace Q484.Katz
open WeierstrassCurve

/-- One change of variables and one radius work throughout the disc,
including in residue characteristic two. -/
theorem N28disc {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
    (a : K) (ha : a ≠ 0) (ha' : a ≠ 1) (R : ℝ) (hR : 0 < R)
    (hgood : ∃ e : VariableChange K,
      let W := entry77CurveFamily26 e a
      ‖W.a₁‖ ≤ 1 ∧ ‖W.a₂‖ ≤ 1 ∧ ‖W.a₃‖ ≤ 1 ∧
      ‖W.a₄‖ ≤ 1 ∧ ‖W.a₆‖ ≤ 1 ∧ ‖W.Δ‖ = 1) :
    ∃ (e : VariableChange K) (r : ℝ), 0 < r ∧ r ≤ R ∧
      ∀ t : K, ‖t - a‖ < r →
      let V := entry77CurveFamily26 e t
      let W := entry77CurveFamily26 e a
      t ≠ 0 ∧ t ≠ 1 ∧ IsUnit (2 * t * (t - 1)) ∧
      2 * t * (t - 1) ≠ 0 ∧
      ‖V.a₁ - W.a₁‖ < 1 ∧ ‖V.a₂ - W.a₂‖ < 1 ∧
      ‖V.a₃ - W.a₃‖ < 1 ∧ ‖V.a₄ - W.a₄‖ < 1 ∧
      ‖V.a₆ - W.a₆‖ < 1 ∧ ‖V.Δ - W.Δ‖ < 1 ∧
      ‖V.a₁‖ ≤ 1 ∧ ‖V.a₂‖ ≤ 1 ∧ ‖V.a₃‖ ≤ 1 ∧
      ‖V.a₄‖ ≤ 1 ∧ ‖V.a₆‖ ≤ 1 ∧ ‖V.Δ‖ = 1 := by
  obtain ⟨e, he⟩ := hgood
  dsimp only at he
  obtain ⟨h₁, h₂, h₃, h₄, h₆, hΔ⟩ := he
  exact ⟨e, entry77CurveFamily26_disc e a ha ha' R hR h₁ h₂ h₃ h₄ h₆ hΔ⟩

end Q484.Katz
