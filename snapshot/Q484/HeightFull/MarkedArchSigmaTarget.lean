import Q484.HeightFull.MarkedArchAffine
import Q484.HeightFull.MarkedArchInclInj
import Q484.HeightFull.MarkedArchSigma
import Q484.HeightFull.MarkedArchClassical
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open WeierstrassCurve.Affine Q484.Crystal Q484.Height Q484.Height.MarkedUnit
open Q484.HeightGrid Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F]
    [Algebra L ℂ] {A : AbelianVariety L}

theorem markedArchSigmaTarget (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (c g₂ g₃ : L) (model : MarkedArchClassical E e s c g₂)
    (aff : A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff)
    (compat : ∀ z x y h, aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1])
    (τ : F →ₐ[L] ℂ) :
    ∃ lg : A.pointsOver F → ℂ,
      (∀ b, model.projC (lg b) = restrictPoints A.variety (changeArrow τ) b) ∧
      Nonempty (MarkedArchSigmaData τ.toRingHom (algebraMap L F g₂)
        (fun b => markedX (aff b)) (fun b => markedY (aff b)) model.S lg) := by
  choose lg law using fun b : A.pointsOver F =>
    model.onto (restrictPoints A.variety (changeArrow τ) b)
  have xy := markedArchAffineXY e g₂ g₃ aff inj compat τ model.projC model.X model.Y model.chart
  refine ⟨lg,law,⟨{
    C := A.pointsOver ℂ
    A := model.U₀
    X := model.X
    Y := model.Y
    ζ := model.ζ
    disc := model.disc
    emb := restrictPoints A.variety (changeArrow τ)
    proj := model.projC
    Λ := model.Λ
    quasi := model.quasi
    periods := model.h
    exactness := model.exactness
    law := law
    nz := ?_
    hp := fun a z he ha => (xy a z he ha).1
    hy := fun a z he ha => (xy a z he ha).2
    ode := ?_
  }⟩⟩
  · intro a z he ha hz
    exact ((map_ne_zero_iff _ (markedArchInclInj A τ)).mpr ha)
      (he.symm.trans ((model.hz z).mp hz))
  · intro v hv
    rw [show τ.toRingHom (algebraMap L F g₂) = algebraMap L ℂ g₂ from τ.commutes g₂]
    exact model.ode v hv
#print axioms markedArchSigmaTarget
end Q484.HeightFull
