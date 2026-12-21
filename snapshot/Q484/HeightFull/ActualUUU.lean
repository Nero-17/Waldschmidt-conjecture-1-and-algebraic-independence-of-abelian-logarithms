import Q484.HeightFull.ActualPolarLawOverlap

namespace Q484.HeightFull
set_option maxHeartbeats 800000

theorem actualUUU {R : Type} [CommRing R] (x y X Y a b : R)
    (cover : IsUnit (X-x) ∨ IsUnit (Y+y)) :
    ∃ z : R, ∀ (φ : R →+* ℂ),
      (φ y)^2 = (φ x)^3 + φ a * φ x + φ b →
      (φ Y)^2 = (φ X)^3 + φ a * φ X + φ b →
      φ X ≠ φ x → φ z = -((φ Y-φ y)/(φ X-φ x)) := by
  rcases cover with h | h
  · obtain ⟨i,hi⟩ := h.exists_right_inv
    refine ⟨-((Y-y)*i), ?_⟩
    intro φ _ _ ne
    have eq := congrArg φ hi
    simp only [map_mul,map_sub,map_one] at eq
    rw [map_neg,map_mul,map_sub]
    congr 1
    apply (eq_div_iff (sub_ne_zero.mpr ne)).mpr
    linear_combination (φ Y - φ y) * eq
  obtain ⟨i,hi⟩ := h.exists_right_inv
  refine ⟨-((X^2+X*x+x^2+a)*i), ?_⟩
  intro φ hp hq ne
  have eq := congrArg φ hi
  simp only [map_mul,map_add,map_one] at eq
  simp only [map_neg,map_mul,map_add,map_pow]
  congr 1
  apply (eq_div_iff (sub_ne_zero.mpr ne)).mpr
  linear_combination (φ Y - φ y) * eq + φ i * hp - φ i * hq

#print axioms actualUUU
end Q484.HeightFull
