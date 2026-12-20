import Q484.JointCrystal.CMReferenceIndex

namespace Q484.JointCrystal
open Q484.Crystal
variable (k : Type) {K α ι : Type} [Field k] [Field K] [Algebra k K]
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

theorem cmReferenceAFSingleton (M : α → ι → M₂) (i : α) :
    periodField k (endoEntries M) {i} = cmOperatorField k (M i) := by
  simp [periodField, endoEntries, cmOperatorField]

theorem cmReferenceAFHodge (M : α → ι → M₂) (i : α)
    (B : M₂) (hd : B.det ≠ 0) (A : ι → M₂)
    (ha : ∀ d a b, A d a b ∈ Set.range (algebraMap k K))
    (he : ∀ d, B * M i d = A d * B)
    (full : 3 ≤ Algebra.trdeg k (periodField k (endoEntries M) {i})) :
    ¬ cmHodgeLine k B := by
  rw [cmReferenceAFSingleton] at full
  exact cmHodgeFull k B hd A (M i) ha he full

theorem cmReferenceAFHodgeTwo (M : α → ι → M₂) (i : α)
    (B : M₂) (hd : B.det ≠ 0) (A : ι → M₂)
    (ha : ∀ d a b, A d a b ∈ Set.range (algebraMap k K))
    (he : ∀ d, B * M i d = A d * B)
    (lower : 2 ≤ Algebra.trdeg k (periodField k (endoEntries M) {i}))
    (line : cmHodgeLine k B) :
    Algebra.trdeg k (periodField k (endoEntries M) {i}) = 2 := by
  refine le_antisymm ?_ lower
  rw [cmReferenceAFSingleton]
  exact (cmOperatorUpper k B hd A (M i) ha he).2 line

#print axioms cmReferenceAFHodge
#print axioms cmReferenceAFHodgeTwo
end Q484.JointCrystal
