import Mathlib
namespace Q484.HeightDisk
open Cardinal
open scoped Cardinal
set_option maxHeartbeats 1500000
theorem receiveEmbedding {K L : Type} [Field K] [Field L] [Countable K]
    (j : K →+* ℂ) (g : K →+* L) (size : #L ≤ #ℂ) :
    ∃ i : L →+* ℂ, i.comp g = j := by
  letI : Algebra K L := g.toAlgebra
  letI : Algebra K ℂ := j.toAlgebra
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K L
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis K ℂ
  have ct : #ℂ = #t :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
      mk_le_aleph0 (by rw [mk_complex]; exact aleph0_lt_continuum)
  obtain ⟨f⟩ := (show #s ≤ #t from (mk_set_le s).trans (size.trans ct.le))
  let a := IntermediateField.adjoin K (Set.range ((↑) : s → L))
  let h : a →ₐ[K] ℂ := (IntermediateField.adjoin K
    (Set.range (((↑) : t → ℂ) ∘ f))).val.comp
    (hs.1.aevalEquivField.symm.trans (ht.1.comp f f.injective).aevalEquivField).toAlgHom
  letI : Algebra a ℂ := h.toRingHom.toAlgebra
  letI : Algebra.IsAlgebraic a L := hs.isAlgebraic_field
  let i : L →ₐ[a] ℂ := IsAlgClosed.lift
  refine ⟨i.toRingHom,?_⟩
  ext x
  exact (i.commutes (algebraMap K a x)).trans (h.commutes x)
#print axioms receiveEmbedding
end Q484.HeightDisk
