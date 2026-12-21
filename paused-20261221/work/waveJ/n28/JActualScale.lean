import Mathlib

namespace Q484.N24
theorem kummer_common_threshold (a : ℤ) (ha : a ≠ 0) (d e : ℕ) :
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p →
      (a : ZMod p) ≠ 0 ∧ (2 : ZMod p) ≠ 0 ∧ d < p ∧ e < p := by
  refine ⟨max (max a.natAbs 2) (max d e), ?_⟩
  intro p _ hB
  obtain ⟨hl, hr⟩ := max_lt_iff.mp hB
  obtain ⟨ha_lt, htwo⟩ := max_lt_iff.mp hl
  obtain ⟨hd, he⟩ := max_lt_iff.mp hr
  refine ⟨?_, ?_, hd, he⟩
  · intro hz
    have hdiv : (p : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hz
    have habs : p ∣ a.natAbs := by
      obtain ⟨k, hk⟩ := hdiv
      refine ⟨k.natAbs, ?_⟩
      rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
    exact (not_le.mpr ha_lt) (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) habs)
  · intro hz
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    exact (not_le.mpr htwo) (Nat.le_of_dvd (by decide) hdiv)
end Q484.N24
