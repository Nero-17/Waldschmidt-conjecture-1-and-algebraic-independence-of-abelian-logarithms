import Q484.HeightFull.MarkedDeletion
import Q484.HeightFull.SigmaExtensionGroup

namespace Q484.HeightFull
open Q484.Height Q484.Height.MarkedProjection

theorem markedOrbitGood {I H B F : Type} {J : I → Type}
    [AddCommGroup H] [AddCommGroup B] [Field F]
    (D : SigmaExtension B F) (φ : H →+ B) (hφ : Function.Injective φ)
    (pts : I → H) (mark : ∀ i, J i → H)
    (P : ∀ i k, D.Point (φ (mark i k))) (good : Good pts mark)
    (base : ∀ i k, (P i k).base = φ (pts i)) :
    (∀ i k, (P i k).base ≠ 0) ∧
    (∀ i k, (P i k).base ≠ φ (mark i k)) ∧
    (∀ i k, (P i k).base ≠ -φ (mark i k)) := by
  refine ⟨?_,?_,?_⟩
  · intro i k
    rw [base]
    exact (map_ne_zero_iff φ hφ).mpr (good i).1
  · intro i k
    rw [base]
    exact fun e => ((good i).2 k).1 (hφ e)
  · intro i k
    rw [base,← map_neg]
    exact fun e => ((good i).2 k).2 (hφ e)

#print axioms markedOrbitGood
end Q484.HeightFull
