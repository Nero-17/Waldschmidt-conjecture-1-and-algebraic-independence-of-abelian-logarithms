import Q484.JointCrystal.CMReferenceFrame
import Q484.JointCrystal.CMReferencePair

namespace Q484.Crystal
open Q484.JointCrystal

variable (k : Type) {K α ι : Type} [Field k] [Field K] [Algebra k K]
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

/-- The CM reference and the ordering may be chosen separately on each finite
family. An algebraic Betti line forces every other class to have full rank. -/
theorem exceptionJointBridge (M : α → ι → M₂)
    (frames : ∀ t : Finset α, ∃ f : CMFrame k M t, f.generator)
    (B : α → M₂) (hd : ∀ i, (B i).det ≠ 0)
    (A : α → ι → M₂)
    (ha : ∀ i d a b, A i d a b ∈ Set.range (algebraMap k K))
    (he : ∀ i d, B i * M i d = A i d * B i) :
    periodBounds k (endoEntries M) ∧
    Set.Subsingleton {i | Algebra.trdeg k (cmOperatorField k (M i)) < 3} ∧
    Set.Subsingleton {i | cmHodgeLine k (B i)} ∧
    ∀ i, cmHodgeLine k (B i) → ∀ j, i ≠ j →
      Algebra.trdeg k (cmOperatorField k (M j)) = 3 := by
  choose f gen using frames
  have bounds := cmFrameBounds f gen
  refine ⟨bounds, ?_, ?_, ?_⟩
  · intro i hi j hj
    exact cmReferenceDefectOfBounds k M bounds hi hj
  · intro i hi j hj
    exact cmHodgeExceptionOfBounds k B hd A M ha he bounds hi hj
  · intro i hi j hij
    refine le_antisymm (cmOperatorUpper k _ (hd j) _ _ (ha j) (he j)).1 ?_
    apply le_of_not_gt
    intro hj
    have hi' := (cmOperatorUpper k _ (hd i) _ _ (ha i) (he i)).2 hi
    exact hij (cmReferenceDefectOfBounds k M bounds
      (hi'.trans_lt (by norm_num : (2 : Cardinal) < 3)) hj)

#print axioms exceptionJointBridge
end Q484.Crystal
