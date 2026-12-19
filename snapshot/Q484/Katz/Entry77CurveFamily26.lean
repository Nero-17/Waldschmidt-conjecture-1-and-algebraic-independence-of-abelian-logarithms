import Q484.Katz.Entry77Disc26
import Q484.Katz.Entry77DUnit26

namespace Q484.Katz
open WeierstrassCurve
noncomputable section

variable {K : Type*} [NormedField K]

/-- The fixed change of variables is applied to the entire Legendre pencil. -/
def entry77CurveFamily26 (e : VariableChange K) (t : K) : WeierstrassCurve K :=
  e • (⟨0, -(1 + t), 0, t, 0⟩ : WeierstrassCurve K)

/-- The fibres at zero and one are used only to extract coefficients. -/
def entry77CurveSlope26 (e : VariableChange K) : WeierstrassCurve K where
  a₁ := (entry77CurveFamily26 e 1).a₁ - (entry77CurveFamily26 e 0).a₁
  a₂ := (entry77CurveFamily26 e 1).a₂ - (entry77CurveFamily26 e 0).a₂
  a₃ := (entry77CurveFamily26 e 1).a₃ - (entry77CurveFamily26 e 0).a₃
  a₄ := (entry77CurveFamily26 e 1).a₄ - (entry77CurveFamily26 e 0).a₄
  a₆ := (entry77CurveFamily26 e 1).a₆ - (entry77CurveFamily26 e 0).a₆

set_option maxHeartbeats 1200000 in
theorem entry77CurveFamily26_affine (e : VariableChange K) (a t : K) :
    entry77CurveFamily26 e t =
      entry77AffineCurve (entry77CurveFamily26 e a) (entry77CurveSlope26 e) a t := by
  apply WeierstrassCurve.ext <;>
    simp only [entry77AffineCurve, entry77CurveSlope26, entry77CurveFamily26,
      variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, variableChange_a₆] <;> ring

variable [IsUltrametricDist K] [CharZero K]

theorem entry77CurveFamily26_disc (e : VariableChange K) (a : K)
    (ha : a ≠ 0) (ha' : a ≠ 1) (R : ℝ) (hR : 0 < R)
    (h₁ : ‖(entry77CurveFamily26 e a).a₁‖ ≤ 1)
    (h₂ : ‖(entry77CurveFamily26 e a).a₂‖ ≤ 1)
    (h₃ : ‖(entry77CurveFamily26 e a).a₃‖ ≤ 1)
    (h₄ : ‖(entry77CurveFamily26 e a).a₄‖ ≤ 1)
    (h₆ : ‖(entry77CurveFamily26 e a).a₆‖ ≤ 1)
    (hΔ : ‖(entry77CurveFamily26 e a).Δ‖ = 1) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∀ t : K, ‖t - a‖ < r →
      let V := entry77CurveFamily26 e t
      let W := entry77CurveFamily26 e a
      t ≠ 0 ∧ t ≠ 1 ∧ IsUnit (2 * t * (t - 1)) ∧
      2 * t * (t - 1) ≠ 0 ∧
      ‖V.a₁ - W.a₁‖ < 1 ∧ ‖V.a₂ - W.a₂‖ < 1 ∧
      ‖V.a₃ - W.a₃‖ < 1 ∧ ‖V.a₄ - W.a₄‖ < 1 ∧
      ‖V.a₆ - W.a₆‖ < 1 ∧ ‖V.Δ - W.Δ‖ < 1 ∧
      ‖V.a₁‖ ≤ 1 ∧ ‖V.a₂‖ ≤ 1 ∧ ‖V.a₃‖ ≤ 1 ∧
      ‖V.a₄‖ ≤ 1 ∧ ‖V.a₆‖ ≤ 1 ∧ ‖V.Δ‖ = 1 := by
  obtain ⟨hpos, hunit⟩ := entry77_D_unit26 ha ha'
  obtain ⟨r, hr, hrR, hdisc⟩ :=
    entry77Disc26_nonzero (entry77CurveFamily26 e a) (entry77CurveSlope26 e)
      a R hR h₁ h₂ h₃ h₄ h₆ hΔ
      (mul_ne_zero (mul_ne_zero two_ne_zero ha) (sub_ne_zero.mpr ha'))
  refine ⟨min r (min ‖a‖ ‖a - 1‖), lt_min hr hpos,
    le_trans (min_le_left _ _) hrR, ?_⟩
  intro t ht
  obtain ⟨ht₀, ht₁, _, hu⟩ := hunit t (lt_min_iff.mp ht).2
  have h := hdisc t (lt_min_iff.mp ht).1
  rw [← entry77CurveFamily26_affine e a t] at h
  exact ⟨ht₀, ht₁, hu, h⟩

end
end Q484.Katz

#print axioms Q484.Katz.entry77CurveFamily26_affine
#print axioms Q484.Katz.entry77CurveFamily26_disc
