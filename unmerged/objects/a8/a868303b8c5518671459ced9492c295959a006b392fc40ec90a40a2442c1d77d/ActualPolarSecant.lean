import Q484.HeightFull.ActualPolarLaw

namespace Q484.HeightFull
set_option maxHeartbeats 600000

/-- The secant in the origin chart, including coincident points.
The two unit hypotheses hold on an open neighbourhood of the origin pair. -/
theorem actualPolarSecant {R : Type} [CommRing R] (a₄ a₆ s₁ w₁ s₂ w₂ : R)
    (h₁ : w₁ * (1 - a₄*s₁*w₁ - a₆*w₁^2) = s₁^3)
    (h₂ : w₂ * (1 - a₄*s₂*w₂ - a₆*w₂^2) = s₂^3)
    (unit : IsUnit (1 - a₄*s₁*(w₂+w₁) - a₆*(w₂^2+w₂*w₁+w₁^2))) :
    ∃ slope μ : R, w₁ = slope * s₁ + μ ∧ w₂ = slope * s₂ + μ ∧
      slope * (1 - a₄*s₁*(w₂+w₁) - a₆*(w₂^2+w₂*w₁+w₁^2)) =
        s₂^2+s₂*s₁+s₁^2+a₄*w₂^2 ∧
      (s₁ = 0 → w₁ = 0 → s₂ = 0 → w₂ = 0 → slope = 0 ∧ μ = 0) := by
  obtain ⟨u,hu⟩ := unit
  let l := (s₂^2+s₂*s₁+s₁^2+a₄*w₂^2) * (↑u⁻¹ : R)
  have hl : l * (↑u : R) = s₂^2+s₂*s₁+s₁^2+a₄*w₂^2 := by
    unfold l
    rw [mul_assoc,Units.inv_mul,mul_one]
  refine ⟨l,w₁-l*s₁,by ring,?_,by rw [← hu,hl],?_⟩
  · apply u.isUnit.mul_left_inj.mp
    have he : (w₂-w₁) * (↑u : R) = (s₂-s₁) * (l * (↑u : R)) := by
      rw [hl,hu]
      linear_combination h₂ - h₁
    linear_combination he
  · intro hs hw ht hv
    simp [l,hs,hw,ht,hv]

#print axioms actualPolarSecant
end Q484.HeightFull

