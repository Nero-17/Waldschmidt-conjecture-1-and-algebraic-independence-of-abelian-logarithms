import Q484.CrystalFull.Descend72NormScaleN7

namespace Q484.CrystalFull
open IsLocalRing

/-- On the special fibre multiply by the sixth power of a local
parameter. The supplied X and Y are the regularised coordinates. -/
theorem descend72NormLeadingN7 {R D k : Type*} [CommRing R] [IsLocalRing R]
    [CommRing D] [Field k] (s : R →+* D) (e : D →+* k)
    (a : Fin 6 → R) (t X Y : D) (ht : e t = 0) (hy : e Y ≠ 0)
    (h : Y ^ 2 = s (a 0) * t ^ 6 + s (a 1) * X * t ^ 4 +
      s (a 2) * Y * t ^ 3 + s (a 3) * X ^ 2 * t ^ 2 +
      s (a 4) * X * Y * t + s (a 5) * X ^ 3)
    [IsLocalHom (e.comp s)] : IsUnit (a 5) := by
  have hh := congrArg e h
  simp only [map_add, map_mul, map_pow, ht, zero_pow (by decide : 6 ≠ 0),
    zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 3 ≠ 0),
    zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at hh
  have hne : e (s (a 5)) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hh
    exact pow_ne_zero 2 hy hh
  exact isUnit_of_map_unit (e.comp s) _ (isUnit_iff_ne_zero.mpr hne)
#print axioms descend72NormLeadingN7
end Q484.CrystalFull
