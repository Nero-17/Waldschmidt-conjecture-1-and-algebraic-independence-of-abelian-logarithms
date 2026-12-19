import Mathlib

namespace Q484.CrystalFull
open IsDiscreteValuationRing

theorem descend72NormNormalize23 {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] (j : R →+* K) (inj : Function.Injective j)
    {t : R} (ht : Irreducible t) (A B C : R)
    (ha : addVal R A = 1) (hb : addVal R B = 0) (hc : addVal R C = 3) :
    ∃ U V : Rˣ, j A / j C = j (U : R) / j t ^ 2 ∧
      j B / j C = j (V : R) / j t ^ 3 := by
  have at' : Associated t A := (addVal_eq_iff_associated t A).mp
    ((addVal_uniformizer ht).trans ha.symm)
  have ct : Associated (t ^ 3) C := (addVal_eq_iff_associated _ _).mp (by
    rw [ht.addVal_pow, hc]
    norm_num)
  obtain ⟨a, rfl⟩ := at'
  obtain ⟨c, rfl⟩ := ct
  obtain ⟨b, rfl⟩ := addVal_eq_zero_iff.mp hb
  have jt : j t ≠ 0 := fun h => ht.ne_zero (inj (h.trans (map_zero j).symm))
  have jc : j (c : R) ≠ 0 := (c.isUnit.map j).ne_zero
  have ci : j (↑(c⁻¹) : R) * j (c : R) = 1 := by rw [← map_mul]; simp
  refine ⟨a * c⁻¹, b * c⁻¹, ?_, ?_⟩
  · rw [Units.val_mul, map_mul, map_mul, map_pow, map_mul,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero 3 jt) jc) (pow_ne_zero 2 jt)]
    linear_combination -j (a : R) * j t ^ 3 * ci
  · rw [Units.val_mul, map_mul, map_pow, map_mul,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero 3 jt) jc) (pow_ne_zero 3 jt)]
    linear_combination -j (b : R) * j t ^ 3 * ci

#print axioms descend72NormNormalize23
end Q484.CrystalFull
