import Mathlib.FieldTheory.Normal.Basic
import Mathlib.Data.Complex.Basic

namespace Q484.MixedSlots

theorem threeGridGaloisLiftN7
    {K L M : Type} [Field K] [Field L] [Algebra K L] [Algebra L ℂ]
    [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L] [Normal K L]
    (φ : M →+* ℂ) (γ : M ≃ₐ[K] M)
    (h : ∀ c, algebraMap L ℂ (algebraMap M L (γ c)) = φ c) :
    ∃ g : L ≃ₐ[K] L, ∀ c, algebraMap L ℂ (g (algebraMap M L c)) = φ c := by
  refine ⟨γ.liftNormal L, fun c => ?_⟩
  rw [AlgEquiv.liftNormal_commutes, h]

#print axioms threeGridGaloisLiftN7

end Q484.MixedSlots
