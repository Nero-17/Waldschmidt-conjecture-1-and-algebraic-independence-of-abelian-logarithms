import Q484.HeightFull.ActualPolarLawPull

namespace Q484.HeightFull
set_option maxHeartbeats 1200000

theorem actualUVU {R : Type} [CommRing R] (A B s w x y : R)
    (hw : w*(1-A*s*w-B*w^2)=s^3)
    (hu : IsUnit (1-A*s*w-B*w^2-x*s^2)) :
    ∃ z : R, (∃ t, z=s*t) ∧ ∀ (φ : R →+* ℂ) (X Y : ℂ),
      φ s=X*φ w → Y*φ w= -1 → X ≠ φ x →
      -((Y-φ y)/(X-φ x))-1/φ s=φ z ∧
      -((φ y-Y)/(φ x-X))-1/φ s=φ z := by
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  refine ⟨s*((x+s*y)*v), ⟨_,rfl⟩, ?_⟩
  intro φ X Y hs hy hX
  have hw' := congrArg φ hw
  have hv' := congrArg φ hv
  simp only [map_mul,map_pow,map_sub,map_one] at hw' hv'
  have wn : φ w ≠ 0 := by
    intro h
    simp [h] at hy
  have eq : 1-φ A*φ s*φ w-φ B*φ w^2 = X*φ s^2 := by
    apply mul_left_cancel₀ wn
    linear_combination hw' + (φ s)^2 * hs
  rw [eq] at hv'
  have sn : φ s ≠ 0 := by
    intro h
    simp [h] at hv'
  have hxy : Y*φ s = -X := by
    linear_combination Y * hs + X * hy
  rw [show φ y-Y = -(Y-φ y) by ring, show φ x-X = -(X-φ x) by ring, neg_div_neg_eq]
  apply and_self_iff.mpr
  simp only [map_mul,map_add]
  have hx := sub_ne_zero.mpr hX
  field_simp
  linear_combination -hxy - (φ x + φ s * φ y) * hv'

#print axioms actualUVU
end Q484.HeightFull
