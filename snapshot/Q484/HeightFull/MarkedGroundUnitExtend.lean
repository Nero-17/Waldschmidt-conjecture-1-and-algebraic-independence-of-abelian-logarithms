import Q484.HeightFull.MarkedArchCurveBasis
import Q484.HeightFull.GoodFixedKer
open Q484.HeightFull
open Filter
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Mixed
open Q484.CompareFull Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency true
open Q484.ChartPhysical Q484.FourierCut

open Q484.OneEquation Q484.TraceComplex Q484.OnePlaceFull Q484.ExtensionsFull
open scoped NumberField

open Q484.Local Q484.Crystal Q484.Division NumberField IsDedekindDomain
open ComplexFactor MarkedProjection
open Q484.AddSection Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjectionData
open WeierstrassCurve.Affine SigmaPeriods
attribute [local instance] sectionAlgebra
set_option autoImplicit false
theorem markedGroundUnitExtend {I : Type} {J : I → Type}
    {L F : Type} [Field L] [Field F] [Algebra L F] [DecidableEq F]
    {G₀ B₀ : Over (Spec (CommRingCat.of L))}
    [GrpObj G₀] [IsCommMonObj G₀] [GrpObj B₀] [IsCommMonObj B₀]
    (datum : MarkedProjectionData G₀ B₀ F J)
    (Rstar : schemePoints G₀ (Over.mk (𝟙 (Spec (.of L)))))
    (good : ∀ i, let b : schemePoints B₀ (Over.mk (𝟙 (Spec (.of L)))) := Additive.ofMul (Rstar.toMul ≫ datum.baseMap i)
      b ≠ 0 ∧ ∀ j, b ≠ datum.mark i j ∧ b ≠ -datum.mark i j) :
    Good (datum.base (restrictPoints G₀ (fieldPointArrow L F) Rstar)) datum.marks := by
  let incl := restrictPoints B₀ (fieldPointArrow L F)
  have ep : Epi (fieldPointArrow L F).left := fieldSpecMap_epi L F
  have inj : Function.Injective incl := restrictPoints_injective B₀ (fieldPointArrow L F)
  intro i
  let b : schemePoints B₀ (Over.mk (𝟙 (Spec (.of L)))) := Additive.ofMul (Rstar.toMul ≫ datum.baseMap i)
  have eq : datum.base (restrictPoints G₀ (fieldPointArrow L F) Rstar) i = incl b := by
    change Additive.ofMul (((fieldPointArrow L F) ≫ Rstar.toMul) ≫ datum.baseMap i) =
      Additive.ofMul ((fieldPointArrow L F) ≫ Rstar.toMul ≫ datum.baseMap i)
    rw [Category.assoc]
  rw [eq]
  refine ⟨(map_ne_zero_iff _ inj).mpr (good i).1, fun j => ?_⟩
  change incl b ≠ incl (datum.mark i j) ∧ incl b ≠ -incl (datum.mark i j)
  rw [← map_neg]
  exact ⟨fun he => ((good i).2 j).1 (inj he), fun he => ((good i).2 j).2 (inj he)⟩
#print axioms markedGroundUnitExtend
end Q484.Height
