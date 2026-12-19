import Q484.HeightFull.ActualPolarLawDense
namespace Q484.HeightFull

/-- Only the two coordinate axes are needed. At the first axis the
negative of the sum is the negative of the first input, and conversely. -/
theorem actualPolarLawAxes {R I : Type} [CommRing R]
    (φ : I → R →+* ℂ) (s w t v r W : R)
    (first : ∃ i, φ i s ≠ 0 ∧ φ i w ≠ 0 ∧ φ i t = 0 ∧
      φ i r = -φ i s ∧ φ i W = -φ i w)
    (second : ∃ j, φ j v ≠ 0) :
    w ≠ 0 ∧ v ≠ 0 ∧ W ≠ 0 ∧ s ≠ t ∧ s ≠ r ∧ t ≠ r := by
  obtain ⟨i,hs,hw,ht,hr,hW⟩ := first
  obtain ⟨j,hv⟩ := second
  refine ⟨fun h => hw (by rw [h,map_zero]), fun h => hv (by rw [h,map_zero]), ?_, ?_, ?_, ?_⟩
  · intro h
    rw [h,map_zero] at hW
    exact hw (neg_eq_zero.mp hW.symm)
  · intro h
    exact hs ((congrArg (φ i) h).trans ht)
  · intro h
    have eq := (congrArg (φ i) h).trans hr
    apply hs
    linear_combination eq / 2
  · intro h
    rw [h,hr] at ht
    exact hs (neg_eq_zero.mp ht)

#print axioms actualPolarLawAxes
end Q484.HeightFull
