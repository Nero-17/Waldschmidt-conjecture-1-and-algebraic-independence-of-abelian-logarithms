import Mathlib

namespace Q484.CrystalFull
open IsDiscreteValuationRing IsLocalRing

/-- A completed branch of residue degree one. The ramification exponent
is already the rank of this branch, even in the inseparable case. -/
theorem descend72NormPole23 {R S : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] [Algebra R S] [Module.Finite R S] [Module.Free R S]
    {π : R} (hπ : Irreducible π) {t : S} (ht : Irreducible t)
    (pos : 0 < Module.finrank R S) (u : Sˣ)
    (ram : algebraMap R S π = ↑u * t ^ Module.finrank R S)
    (x : S) (hx : x ≠ 0) :
    addVal R (Algebra.norm R x) = Module.length S (S ⧸ Ideal.span {x}) := by
  have h := congrArg (Algebra.norm R) ram
  rw [Algebra.norm_algebraMap, map_mul, map_pow] at h
  have hn : Algebra.norm R t ≠ 0 := by
    intro hz
    rw [hz, zero_pow pos.ne', mul_zero] at h
    exact pow_ne_zero _ hπ.ne_zero h
  obtain ⟨m, w, hw⟩ := eq_unit_mul_pow_irreducible hn hπ
  have he := congrArg (addVal R) h
  rw [hπ.addVal_pow, addVal_mul, addVal_eq_zero_iff.mpr (u.isUnit.map (Algebra.norm R)),
    zero_add, addVal_pow, addVal_def _ w hπ m hw, nsmul_eq_mul, ← Nat.cast_mul] at he
  have hm : m = 1 := Nat.eq_of_mul_eq_mul_left pos (by
    rw [mul_one]
    exact (ENat.natCast_inj.mp he).symm)
  obtain ⟨n, v, rfl⟩ := eq_unit_mul_pow_irreducible hx ht
  rw [map_mul, map_pow, addVal_mul, addVal_eq_zero_iff.mpr (v.isUnit.map (Algebra.norm R)),
    zero_add, addVal_pow, addVal_def _ w hπ m hw, hm, Nat.cast_one, nsmul_one,
    Ideal.span_singleton_mul_left_unit v.isUnit, ← Ideal.span_singleton_pow,
    ← ht.maximalIdeal_eq, length_quotient_pow_maximalIdeal]

#print axioms descend72NormPole23
end Q484.CrystalFull
