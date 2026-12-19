import Q484.JointCrystal.CMReferenceAFHodge
import Q484.JointCrystal.CMReferenceFrame

namespace Q484.Crystal
open Q484.JointCrystal
variable {k K α ι : Type} [Field k] [Field K] [Algebra k K]
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

theorem exceptionFullBridge {M : α → ι → M₂} (i : α)
    (f : CMFrame k M {i}) {Z : Type} (realize : Z → M₂)
    (disputedAF : ∀ z : Z, ∀ ξ : Matrix (Fin 2) (Fin 2) k,
      (∑ a, ∑ b, algebraMap k K (ξ a b) * realize z a b) ∈ (⊥ : IntermediateField k K))
    (cycle : ι → Z) (compat : ∀ d, f.A d = realize (cycle d))
    (B : M₂) (hd : B.det ≠ 0) (A : ι → M₂)
    (ha : ∀ d a b, A d a b ∈ Set.range (algebraMap k K))
    (he : ∀ d, B * M i d = A d * B) :
    ¬ cmHodgeLine k B := by
  apply cmReferenceAFHodge k M i B hd A ha he
  rw [cmFrameConditional f realize disputedAF cycle compat]
  simp

#print axioms exceptionFullBridge
end Q484.Crystal
