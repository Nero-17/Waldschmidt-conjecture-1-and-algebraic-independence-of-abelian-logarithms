import Q484.CrystalFull.TransportCardinalLift

namespace Q484.CrystalFull
open Polynomial Cardinal

private theorem deuring72_simple_countable {L : Type} [Field L] [CharZero L] (j : L) :
    Countable (IntermediateField.adjoin ℚ ({j} : Set L)) := by
  have h : (IntermediateField.adjoin ℚ ({j} : Set L) : Set L).Countable := by
    apply (Set.countable_range (fun t : ℚ[X] × ℚ[X] =>
      aeval j t.1 / aeval j t.2)).mono
    intro x hx
    obtain ⟨r, s, he⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ (α := j) x).mp hx
    exact ⟨(r, s), he.symm⟩
  exact h.to_subtype

private theorem deuring72_closure_countable (F L : Type) [Field F] [Field L]
    [Algebra F L] [Countable F] : Countable (algebraicClosure F L) := by
  have h : (algebraicClosure F L : Set L).Countable := by
    apply (Set.countable_iUnion (fun f : F[X] => (f.rootSet_finite L).countable)).mono
    intro x hx
    obtain ⟨f, hf, he⟩ := mem_algebraicClosure_iff.mp hx
    exact Set.mem_iUnion.mpr ⟨f, (mem_rootSet_of_ne hf).mpr he⟩
  exact h.to_subtype

theorem deuring72_small_field {L : Type} [Field L] [CharZero L] [IsAlgClosed L] (j : L) :
    ∃ K : Subfield L, j ∈ K ∧ Countable K ∧ IsAlgClosed K ∧ Nonempty (K →+* ℂ) := by
  let F := IntermediateField.adjoin ℚ ({j} : Set L)
  let K := algebraicClosure F L
  have hF : Countable F := deuring72_simple_countable j
  have hK : Countable K := deuring72_closure_countable F L
  have hc : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  have hj : j ∈ K := K.algebraMap_mem (⟨j, IntermediateField.mem_adjoin_simple_self ℚ j⟩ : F)
  refine ⟨K.toSubfield, hj, hK, hc, ?_⟩
  exact transportCardinalLift K ((Cardinal.mk_le_aleph0_iff.mpr hK).trans
    Cardinal.aleph0_lt_continuum.le)

#print axioms deuring72_small_field

end Q484.CrystalFull
