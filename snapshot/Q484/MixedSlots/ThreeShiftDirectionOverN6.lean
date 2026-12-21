import Q484.MixedSlots.ThreeShiftActualCostN6
namespace Q484.MixedSlots
open Q484.Mixed Q484.Local
open Q484.CompareFull Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open Q484.ChartPhysical Q484.FourierCut
open Q484.OneEquation Q484.TraceComplex Q484.OnePlaceFull Q484.ExtensionsFull
open scoped Classical NumberField

theorem threeShiftDirectionOverN6 {L F : Type} [Field L] [Field F] [NumberField L] [NumberField F]
    [Algebra L F] [IsScalarTower ℚ L F] [Algebra L ℂ] {k d : ℕ}
    (σ : F →ₐ[ℚ] ℂ) (hσ : ∀ z, σ (algebraMap L F z) = algebraMap L ℂ z)
    (M : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (h : (Fin k → Fin d) → L) :
    let direction := globalFullTransform M (fun i => algebraMap L ℂ (h i))
    let h₀ := fun i => algebraMap L F (h i)
    globalFullTransform M (fun i => σ (h₀ i)) = direction ∧
    ∀ γ : F ≃ₐ[L] F,
      globalFullTransform M (fun i => (orbitEmbedding σ γ).toRingHom (h₀ i)) = direction := by
  intro direction h₀
  constructor
  · exact congrArg (globalFullTransform M) (funext fun i => hσ (h i))
  · intro γ
    apply congrArg (globalFullTransform M)
    funext i
    change σ (γ (algebraMap L F (h i))) = algebraMap L ℂ (h i)
    rw [γ.commutes, hσ]

#print axioms threeShiftDirectionOverN6
end Q484.MixedSlots
