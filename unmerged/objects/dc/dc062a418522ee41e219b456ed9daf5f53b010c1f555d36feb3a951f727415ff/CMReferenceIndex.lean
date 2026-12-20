import Q484.JointCrystal.CMReferenceHodge
import Q484.Crystal.DefectConjugate
import Q484.Crystal.DefectField

namespace Q484.JointCrystal
open Q484.Crystal

theorem cmReferenceIndex (k : Type) {K α ι : Type} [Field k] [Field K] [Algebra k K]
    (M : α → ι → Matrix (Fin 2) (Fin 2) K) (s : Finset α) (e : Fin s.card ≃ ↥s) :
    periodField k (endoEntries M) s = ⨆ r, cmOperatorField k (M (e r)) := by
  have eq : (⋃ i ∈ s, endoEntries M i) = ⋃ r, endoEntries M (e r) := by
    ext z
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i,hi,h⟩
      exact ⟨e.symm ⟨i,hi⟩, by simpa using h⟩
    · rintro ⟨r,h⟩
      exact ⟨e r,(e r).property,h⟩
  rw [periodField, eq, IntermediateField.adjoin_iUnion]
  rfl

#print axioms cmReferenceIndex
end Q484.JointCrystal
