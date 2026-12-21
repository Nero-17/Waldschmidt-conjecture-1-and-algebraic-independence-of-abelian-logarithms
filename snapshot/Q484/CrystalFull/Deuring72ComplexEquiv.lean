import Mathlib

namespace Q484.CrystalFull
open Cardinal

theorem deuring72_complex_equiv (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (h : #L = Cardinal.continuum) : Nonempty (L ≃+* ℂ) := by
  have he : #L = #ℂ := h.trans Cardinal.mk_complex.symm
  have hl : ℵ₀ < #L := h.symm ▸ Cardinal.aleph0_lt_continuum
  exact IsAlgClosed.ringEquiv_of_equiv_of_charZero hl (Cardinal.eq.mp he)

#print axioms deuring72_complex_equiv

end Q484.CrystalFull
