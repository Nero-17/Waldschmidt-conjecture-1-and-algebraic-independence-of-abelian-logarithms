import Mathlib

namespace Q484.HeightFull

variable {R S : Type} [CommRing R] [CommRing S]

theorem picSourceSpan_map (φ : R →+* S) {a b f : R}
    (h : Ideal.span {a,b} = Ideal.span {f}) :
    Ideal.span {φ a,φ b} = Ideal.span {φ f} := by
  simpa only [Ideal.map_span, Set.image_insert_eq, Set.image_singleton] using
    congrArg (Ideal.map φ) h

theorem picSourceSpan_ne_zero (φ : R →+* S) {a b f : R}
    (h : Ideal.span {a,b} = Ideal.span {f}) (hne : φ a ≠ 0 ∨ φ b ≠ 0) :
    φ f ≠ 0 := by
  intro hf
  have he := picSourceSpan_map φ h
  rw [hf, Ideal.span_singleton_eq_bot.mpr rfl] at he
  have hs : ({φ a, φ b} : Set S) ⊆ (⊥ : Ideal S) := Ideal.span_le.mp he.le
  rcases hne with ha | hb
  · exact ha (Ideal.mem_bot.mp (hs (by simp)))
  · exact hb (Ideal.mem_bot.mp (hs (by simp)))

end Q484.HeightFull

#print axioms Q484.HeightFull.picSourceSpan_map
#print axioms Q484.HeightFull.picSourceSpan_ne_zero
