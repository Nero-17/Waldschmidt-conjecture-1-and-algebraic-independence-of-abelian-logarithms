import Q484.HeightFull.ActualPolarLaw

namespace Q484.HeightFull

/-- Choose the regular section before restricting to the overlap. On every
further test on which s is invertible it gives the same chord correction. -/
theorem actualPolarLawPull {R : Type*} [CommRing R]
    (s w d x y : R) (hw : w = s ^ 2 * d)
    (hd : ∃ t : R, d = s * t) (hu : IsUnit (1 - x * s * d)) :
    ∃ z : R, (∃ t, z = s * t) ∧
      ∀ {S : Type} [CommRing S] (φ : R →+* S) (m r : S),
        m * (φ s - φ x * φ w) = -1 - φ y * φ w → φ s * r = 1 →
        -m - r = φ z := by
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  obtain ⟨t,ht⟩ := hd
  refine ⟨(x + s * y) * d * v, ⟨(x + s * y) * t * v, by rw [ht]; ring⟩, ?_⟩
  intro S inst φ m r hm hr
  have hv' := congrArg φ hv
  simp only [map_mul,map_sub,map_one] at hv'
  rw [hw,map_mul,map_pow] at hm
  have eq : (-m - r) * (1 - φ x * φ s * φ d) = (φ x + φ s * φ y) * φ d := by
    suffices he : (-m - r) * (1 - φ x * φ s * φ d) * φ s = (φ x + φ s * φ y) * φ d * φ s by
      have h := congrArg (fun a => a * r) he
      simpa only [mul_assoc _ (φ s) r,hr,mul_one] using h
    linear_combination -hm - (1 - φ x * φ s * φ d) * hr
  simp only [map_mul,map_add]
  rw [← eq, mul_assoc, hv', mul_one]

#print axioms actualPolarLawPull
end Q484.HeightFull

