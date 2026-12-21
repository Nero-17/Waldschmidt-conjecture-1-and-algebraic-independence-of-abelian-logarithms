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
theorem markedGroundExpP {I L : Type} [Field L] [Algebra L ℂ]
    {A : AbelianVariety L} (E : VectorExtension A)
    {G : Over (Spec (.of L))} [GrpObj G] [IsCommMonObj G]
    (liftV : I → (G ⟶ E.total)) [∀ i, IsMonHom (liftV i)]
    (Rstar : schemePoints G (fieldSource L)) (R : I → E.points)
    (hR : ∀ i, markedGroundMap (liftV i) Rstar = R i)
    (expV : ℂ × ℂ →+ E.ambientPoints ℂ) (z t : I → ℂ)
    (log : ∀ i, restrictPoints E.total (fieldPointArrow L ℂ) (R i) = expV (z i,t i))
    (n : ℕ) (F : Type) [Field F] [CharZero F] [Algebra L F] [Algebra F ℂ] [IsScalarTower L F ℂ] :
    let ρ := restrictPoints E.total (changeArrow (IsScalarTower.toAlgHom L F ℂ))
    ∀ i, gridVectorHom E liftV ρ i (restrictPoints G (fieldPointArrow L F) (n • Rstar)) =
      expV (n • z i,n • t i) := by
  intro ρ i
  have arrow : changeArrow (IsScalarTower.toAlgHom L F ℂ) ≫ fieldPointArrow L F =
      fieldPointArrow L ℂ := by
    apply Over.OverMorphism.ext
    exact (Category.comp_id _).symm.trans
      (Over.w (changeArrow (IsScalarTower.toAlgHom L F ℂ) ≫ fieldPointArrow L F))
  rw [map_nsmul,map_nsmul,show (n • z i,n • t i) = n • (z i,t i) by rfl,map_nsmul,← log,← hR]
  apply congrArg (fun x : E.ambientPoints ℂ => n • x)
  apply Additive.toMul.injective
  change changeArrow (IsScalarTower.toAlgHom L F ℂ) ≫ ((fieldPointArrow L F ≫ Rstar.toMul) ≫ liftV i) =
    fieldPointArrow L ℂ ≫ (Rstar.toMul ≫ liftV i)
  rw [Category.assoc,← Category.assoc,arrow]
#print axioms markedGroundExpP
end Q484.Height
