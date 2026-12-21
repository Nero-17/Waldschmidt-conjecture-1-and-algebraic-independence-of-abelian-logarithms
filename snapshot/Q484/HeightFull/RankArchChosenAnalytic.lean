import Q484.HeightComplex.RankArchChosenAffine
import Q484.HeightComplex.RankArchLattice
import Q484.HeightFull.RankArchChosenActual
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
private theorem rankArchChosenSpan (P : FW.Periods) (z : ℂ) :
    ∃ a b : ℝ, z = a * P.a + b * P.b := by
  let f : (ℝ × ℝ) →ₗ[ℝ] ℂ :=
    { toFun := fun x => x.1 • P.a + x.2 • P.b
      map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := by intro r x; simp [smul_add, mul_smul] }
  have hi : Function.Injective f := by
    intro x y h
    have he := P.independent (x - y).1 (x - y).2 (by
      have hz : f (x - y) = 0 := by rw [map_sub,h,sub_self]
      simpa [f,Complex.real_smul] using hz)
    exact sub_eq_zero.mp (Prod.ext he.1 he.2)
  have hd : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by
    simp [Module.finrank_prod, Complex.finrank_real_complex]
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi z
  exact ⟨x.1,x.2,by simpa [f,Complex.real_smul] using hx.symm⟩


theorem rankArchChosenAnalytic [NumberField K] (L : Type) [Field L] [CharZero L] [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ]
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
    let exp := ψ.toAddMonoidHom.comp (φ.toAddMonoidHom.comp data.projC)
    (∀ t, data.S t ≠ 0 → ∃ h, proj t = Point.some (data.X t) (data.Y t/2) h) →
    Function.Surjective exp ∧ Function.Injective data.Λ ∧
    (∀ t, exp t = 0 ↔ ∃ a, data.Λ a = t) ∧
    SigmaPeriods data.S data.Λ data.quasi ∧ W.a₁ = 0 ∧ W.a₂ = 0 ∧ W.a₃ = 0 ∧
    SlopeDisc data.S data.U₀ data.X data.Y data.ζ ⊤ ∧
    (∀ t, data.S t ≠ 0 → ∃ h, exp t = Point.some (data.X t) (data.Y t/2) h) ∧
    (∀ t, data.S t = 0 ↔ exp t = 0) ∧
    ∀ z : ℂ, ∃ a b : ℝ, z = a * data.Λ (1,0) + b * data.Λ (0,1) := by
  intro W moveL proj φ ψ exp aff
  have e0 (t) : exp t = 0 ↔ data.projC t = 0 := by
    change ψ (φ (data.projC t)) = 0 ↔ _
    rw [map_eq_zero_iff _ ψ.injective,map_eq_zero_iff _ φ.injective]
  refine ⟨ψ.surjective.comp (φ.surjective.comp data.onto), (rankArchLattice data).1,
    fun t => (e0 t).trans (data.exactness t), data.h, rfl,rfl,rfl,data.disc,
    rankArchChosenAffine L g₂ g₃ u data.projC data.S data.X data.Y aff,
    fun t => (data.hz t).trans (e0 t).symm,?_⟩
  intro z
  simpa [data.eq,FW.period] using rankArchChosenSpan data.periods z

#print axioms rankArchChosenAnalytic
end Q484.HeightFull
