import Q484.HeightFull.ActionPolarParam

namespace Q484.HeightFull

variable {R : Type*} [CommRing R]

/-- In the Y-chart put s = -X/Y and w = -Z/Y. The second quotient
vanishes at the origin, without cancellation in the section ring. -/
theorem actualPolarLawFactor (s w a b : R)
    (cubic : w = s ^ 3 + a * s * w ^ 2 + b * w ^ 3)
    (unit : IsUnit (1 - b * w ^ 2)) :
    ∃ d : R, w = s ^ 2 * d ∧ ∃ t : R, d = s * t := by
  obtain ⟨v,hv⟩ := unit.exists_right_inv
  have hw : w = s * ((s ^ 2 + a * w ^ 2) * v) := by
    calc
      w = w * ((1 - b * w ^ 2) * v) := by rw [hv,mul_one]
      _ = s * ((s ^ 2 + a * w ^ 2) * v) := by
        linear_combination v * cubic
  let q := (s ^ 2 + a * w ^ 2) * v
  have hq : w = s * q := hw
  refine ⟨s * ((1 + a * q ^ 2) * v), ?_, _, rfl⟩
  calc
    w = s * ((s ^ 2 + a * w ^ 2) * v) := hw
    _ = _ := by rw [hq]; ring

/-- For the affine correction -m the incoming origin chart subtracts
1/s. The resulting regular expression has value zero at s = 0. -/
theorem actualPolarLawRegular (s w d x y : R) (hw : w = s ^ 2 * d)
    (hd : ∃ t : R, d = s * t) (hu : IsUnit (1 - x * s * d)) :
    ∃ z : R, (∃ t : R, z = s * t) ∧
      ∀ m r : R, m * (s - x * w) = -1 - y * w → s * r = 1 → -m - r = z := by
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  refine ⟨(x + s * y) * d * v, ?_, ?_⟩
  · obtain ⟨t,ht⟩ := hd
    exact ⟨(x + s * y) * t * v, by rw [ht]; ring⟩
  intro m r hm hr
  rw [hw] at hm
  have eq : (-m - r) * (1 - x * s * d) = (x + s * y) * d := by
    calc
      _ = ((-m - r) * (1 - x * s * d) * s) * r := by
        rw [mul_assoc _ s r,hr,mul_one]
      _ = ((x + s * y) * d * s) * r := by
        congr 1
        linear_combination -hm - (1 - x * s * d) * hr
      _ = _ := by rw [mul_assoc _ s r,hr,mul_one]
  rw [← eq, mul_assoc, hv, mul_one]

#print axioms actualPolarLawFactor
#print axioms actualPolarLawRegular
end Q484.HeightFull
