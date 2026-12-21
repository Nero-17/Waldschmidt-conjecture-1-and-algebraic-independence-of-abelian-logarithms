import JEnd48PointOne
import JEnd48PointTwo
import JEnd48FactorOne
import JEnd48FactorTwo

namespace Q484.End48
theorem quintic_points {K : Type*} [Field K] [CharZero K]
    (θ : K) (h : θ ^ 5 = θ ^ 3 + 1) :
    ∃ x y : Fin 2 → K, x 0 = θ ∧ y 0 = θ⁻¹ ∧
      (∀ i, y i ^ 2 = x i ^ 3 - x i) ∧
      (∀ i, x i ≠ 0) ∧
      IsSquare (x 1 / (θ - 1)) ∧
      IsSquare ((x 1 - 1) * θ * (θ - 1)) ∧ IsSquare ((x 1 + 1) * θ) := by
  obtain ⟨p₁, hn, hm⟩ := pointOne_descent θ h
  have p₂ := point_two_on_curve θ (by linear_combination h)
  obtain ⟨eq, ne⟩ := factor_one θ h
  obtain ⟨minus, plus⟩ := factor_two θ h
  refine ⟨![θ, -3 - θ + 5 * θ ^ 2 + 4 * θ ^ 3],
    ![θ⁻¹, 5 + 17 * θ + 14 * θ ^ 2 - θ ^ 3 - 4 * θ ^ 4],
    rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact p₁
    · exact p₂
  · intro i
    fin_cases i
    · exact hn
    · exact ne
  · refine ⟨2 + 2 * θ + θ ^ 4, ?_⟩
    apply (div_eq_iff hm).mpr
    exact eq.trans (by ring)
  · exact ⟨-2 - θ + θ ^ 2, minus.trans (pow_two _)⟩
  · exact ⟨-θ - 2 * θ ^ 2 - θ ^ 3 + θ ^ 4, plus.trans (pow_two _)⟩

#print axioms quintic_points
end Q484.End48
