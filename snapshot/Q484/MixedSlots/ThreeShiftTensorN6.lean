import Q484.MixedSlots.ThreeShiftDirectionOverN6
import Q484.Tensor.Relabel
namespace Q484.MixedSlots
open Q484.Smooth Q484.Quant
open scoped Classical NumberField
theorem threeShiftTensorN6 {L F : Type} [Field L] [Field F] [NumberField L] [NumberField F]
    [Algebra L F] [IsScalarTower ℚ L F] [Algebra L ℂ] {k d : ℕ}
    (σ : F →ₐ[ℚ] ℂ) (hσ : ∀ z, σ (algebraMap L F z) = algebraMap L ℂ z)
    (S : Matrix (Fin d) (Fin d) ℂ) (h : (Fin k → Fin d) → L) :
    let direction := (Q484.Tensor.tensorMatrix k S).mulVec (algebraMap L ℂ ∘ h)
    let h₀ := fun i => algebraMap L F (h i)
    globalFullTransform (fun _ : Fin k => S.transpose) (fun i => σ (h₀ i)) = direction ∧
    ∀ γ : F ≃ₐ[L] F,
      globalFullTransform (fun _ : Fin k => S.transpose)
        (fun i => (orbitEmbedding σ γ).toRingHom (h₀ i)) = direction := by
  exact threeShiftDirectionOverN6 σ hσ (fun _ : Fin k => S.transpose) h

#print axioms threeShiftTensorN6
end Q484.MixedSlots
