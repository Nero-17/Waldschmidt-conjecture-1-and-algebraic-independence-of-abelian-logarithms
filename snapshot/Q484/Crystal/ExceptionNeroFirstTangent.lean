import Q484.Crystal.ExceptionNeroFirstPhysicalScalar
import Q484.MixedSlots.ThreeShiftInverseBoundsN6
namespace Q484.Crystal.NeroFirstCopy
open Q484.MixedSlots Q484.Tensor Q484.Smooth Q484.Quant
open scoped Classical NumberField
set_option backward.isDefEq.respectTransparency true
theorem firstTangent {I J L : Type} [Fintype J] [Field L] [NumberField L]
    [Algebra L ℂ] {k d : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k)
    (e : Coord I J ≃ Fin d) (S : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (hs : ∀ l, (S l).det ≠ 0) (c : ℂ) (hc : c ≠ 0)
    (B : I × Fin 4 → Matrix (Fin 2) (Fin 2) L)
    (u : J × (Fin k → Fin 2) → L) :
    let Y := receiveMatrix e c (fun l => S (original w first l))
    let h := firstA w first B e u
    let direction := (tensorMatrix k (physical w first S e)).mulVec (algebraMap L ℂ ∘ h)
    Y.det ≠ 0 ∧
    ∀ {F : Type} [Field F] [NumberField F] [Algebra L F] [IsScalarTower ℚ L F]
      (σ : F →ₐ[ℚ] ℂ), (∀ z, σ (algebraMap L F z) = algebraMap L ℂ z) →
      globalFullTransform (fun _ : Fin k => Y.transpose)
        (fun i => σ (algebraMap L F (h i))) = direction ∧
      ∀ γ : F ≃ₐ[L] F,
        globalFullTransform (fun _ : Fin k => Y.transpose)
          (fun i => (orbitEmbedding σ γ).toRingHom (algebraMap L F (h i))) = direction := by
  intro Y h direction
  refine ⟨receiveMatrix_det_ne_zero e c _ hc (fun _ => hs _), ?_⟩
  intro F _ _ _ _ σ hσ
  have hdir : (tensorMatrix k Y).mulVec (algebraMap L ℂ ∘ h) = direction :=
    firstPhysicalScalar w first e S c B (algebraMap L ℂ) u
  rw [← hdir]
  exact threeShiftTensorN6 σ hσ Y h

#print axioms firstTangent
end Q484.Crystal.NeroFirstCopy
