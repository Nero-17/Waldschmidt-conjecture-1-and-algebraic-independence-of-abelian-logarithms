import Mathlib
namespace Q484.CrystalFull
open Cardinal
set_option maxHeartbeats 1200000

theorem transportCardinalLift (F : Type) [Field F] [CharZero F]
    (h : Cardinal.mk F ≤ Cardinal.continuum) : Nonempty (F →+* ℂ) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ F
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℚ ℂ
  have ct : #ℂ = #t := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ ht (by simp) (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)
  have st : #s ≤ #t := by
    rw [← ct, Cardinal.mk_complex]
    exact (Cardinal.mk_subtype_le _).trans h
  obtain ⟨e⟩ : Nonempty (s ↪ t) := st
  have ind := ht.1.comp e e.injective
  let A := Algebra.adjoin ℚ (Set.range ((↑) : s → F))
  let f : A →+* ℂ := (Subalgebra.val _).toRingHom.comp
    (hs.1.aevalEquiv.symm.trans ind.aevalEquiv).toRingEquiv.toRingHom
  have inj : Function.Injective f := Subtype.val_injective.comp
    (hs.1.aevalEquiv.symm.trans ind.aevalEquiv).injective
  letI : Algebra A ℂ := f.toAlgebra
  haveI : FaithfulSMul A ℂ := (faithfulSMul_iff_algebraMap_injective A ℂ).mpr inj
  haveI : Algebra.IsAlgebraic A F := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift : F →ₐ[A] ℂ).toRingHom⟩
#print axioms transportCardinalLift
end Q484.CrystalFull

