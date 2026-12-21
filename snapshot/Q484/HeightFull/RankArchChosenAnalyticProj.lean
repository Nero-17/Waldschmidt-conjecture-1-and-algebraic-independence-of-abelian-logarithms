import Q484.HeightFull.RankArchChosenAnalytic
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K]
    {C : AbelianVariety K} {T : Over (Spec (CommRingCat.of K))} [GrpObj T]
    [IsCommMonObj T]
    [Algebra K ℂ]
open Q484.Height.IntegralTorus

open Q484.Height Q484.Height.MarkedUnit Filter Topology
local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "BK" => schemePoints C.variety O
open Q484.AddGraph
attribute [local instance] sectionAlgebra
open Q484.HeightComplex Q484.Main Q484.Curve Q484.HeightGrid WeierstrassCurve.Affine
open Q484.Height.ComplexFactor Q484.Height.MarkedProjection Q484.Crystal
set_option quotPrecheck false
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
theorem rankArchChosenAnalyticProj [NumberField K] (L : Type) [Field L] [CharZero L] [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ]
    (Vec : VectorExtension C)
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (s : ∀ i, standardObject C e i ⟶ Vec.total) (c g₂ : K)
    (data : MarkedArchClassical Vec e s c g₂)
    (g₃ : K) [(((markedShort g₂ g₃).baseChange K).baseChange ℂ).toAffine.IsElliptic]
    (u : C.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange K).baseChange ℂ).Point) :
    let W := markedShort g₂ g₃
    let moveL := markedTransport (markedComplexCurve (F:=K) g₂ g₃)
    let proj := moveL.toAddMonoidHom.comp (u.toAddMonoidHom.comp data.projC)
    let φ := u.trans (moveL.trans (markedTransport (vectorGridShort (L:=ℂ) g₂ g₃)).symm)
    let ψ := (markedTransport (vectorGridShort (L:=ℂ) g₂ g₃)).trans (markedTransport (markedComplexCurve (F:=L) g₂ g₃)).symm
    let exp₀ := ψ.toAddMonoidHom.comp (φ.toAddMonoidHom.comp data.projC)
    let exp := (markedTransport (markedComplexCurve (F:=L) g₂ g₃)).symm.toAddMonoidHom.comp proj
    (∀ t, data.S t ≠ 0 → ∃ h, proj t = Point.some (data.X t) (data.Y t/2) h) →
    exp₀ = exp ∧ Function.Surjective exp ∧ Function.Injective data.Λ ∧
    (∀ t, exp t = 0 ↔ ∃ a, data.Λ a = t) ∧
    SigmaPeriods data.S data.Λ data.quasi ∧ W.a₁ = 0 ∧ W.a₂ = 0 ∧ W.a₃ = 0 ∧
    SlopeDisc data.S data.U₀ data.X data.Y data.ζ ⊤ ∧
    (∀ t, data.S t ≠ 0 → ∃ h, exp t = Point.some (data.X t) (data.Y t/2) h) ∧
    (∀ t, data.S t = 0 ↔ exp t = 0) ∧
    ∀ z : ℂ, ∃ a b : ℝ, z = a * data.Λ (1,0) + b * data.Λ (0,1) := by
  intro W moveL proj φ ψ exp₀ exp aff
  have eq : exp₀ = exp := by
    ext t
    let f := markedTransport (vectorGridShort (L:=ℂ) g₂ g₃)
    let g := markedTransport (markedComplexCurve (F:=L) g₂ g₃)
    change g.symm (f (f.symm (proj t))) = g.symm (proj t)
    rw [f.apply_symm_apply]
  refine ⟨eq,?_⟩
  rw [← eq]
  exact rankArchChosenAnalytic L Vec e s c g₂ data g₃ u aff

#print axioms rankArchChosenAnalyticProj
end Q484.HeightFull
