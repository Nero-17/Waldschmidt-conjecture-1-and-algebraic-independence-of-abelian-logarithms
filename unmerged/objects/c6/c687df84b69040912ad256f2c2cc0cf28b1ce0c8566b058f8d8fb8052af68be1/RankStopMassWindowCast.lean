import Q484.HeightFull.RankStopMassWindow
import Q484.SingleCrystal.ChainRootAxisCast
namespace Q484.JointCrystal.ManyNodeVectorModel
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division Q484.Height Q484.HeightGrid WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3700000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {K F : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field F] [NumberField F]
    [Algebra K F] [Algebra F ℂ] [IsScalarTower K F ℂ]
    (M : ManyNodeVectorModel K) {g₂ : K} (D : MarkedArchClassical M.E M.e M.s M.c g₂)
    (g₃ : K) (φ : M.A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective φ)
    (compat : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1])
    (deg : M.E.degree = 1)
set_option quotPrecheck false
local notation "W" => (markedShort g₂ g₃)
local notation "τ" => (IsScalarTower.toAlgHom K F ℂ)

open Q484.Height.MarkedProjection
include inj compat in
theorem rankStopMassWindowCast
    {I : Type} {J : I → Type} [∀ i, Fintype (J i)] {i : I}
    {C : EllipticChart J} (hS : C.S = D.S) (hX : C.X = D.X) (hY : C.Y = D.Y)
    (chart : WindowChart C D.periods D.Λ D.quasi i W F)
    (ρ : M.A.pointsOver ℂ ≃+ Point (((markedShort g₂ g₃).baseChange F).baseChange ℂ))
    (hu : ∀ z, chart.u z = ρ (D.projC z)) :
    ∀ y, ρ (restrictPoints M.A.variety (changeArrow τ) y) = complexPointEmbedding W F (φ y) := by
  obtain ⟨ρ',law,cast⟩ := M.chainRootAxisCast D g₃ φ inj compat chart.u chart.onto
    (by rw [← hS,← hX,← hY]; exact chart.aff) (by rw [← hS]; exact chart.zeroes)
  intro y
  rw [← cast]
  obtain ⟨z,hz⟩ := D.onto (restrictPoints M.A.variety (changeArrow τ) y)
  rw [← hz,law,hu]

private theorem transportEq {U V X : WeierstrassCurve.Affine ℂ}
    (e : U = V) (f : U = X) (g : V = X) (x : X.Point) :
    bettiPointCast e ((markedTransport f).symm x) = (markedTransport g).symm x := by
  subst V X
  rfl

theorem rankStopMassWindowExp
    (L : Type) [Field L] [CharZero L] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
    [Algebra L ℂ] [IsScalarTower K L ℂ] [IsScalarTower F L ℂ] [DecidableEq L]
    (u : M.A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange K).baseChange ℂ).Point)
    (proj : ℂ →+ (markedShort (algebraMap K ℂ g₂) (algebraMap K ℂ g₃)).Point)
    (hproj : proj = (markedTransport (markedComplexCurve (F:=K) g₂ g₃)).toAddMonoidHom.comp
      (u.toAddMonoidHom.comp D.projC))
    (betti : CurveBetti W L)
    (hexp : betti.exp = (markedTransport (markedComplexCurve (F:=L) g₂ g₃)).symm.toAddMonoidHom.comp proj) :
    let ρ := u.trans ((markedTransport (markedComplexCurve (F:=K) g₂ g₃)).trans
      (markedTransport (markedComplexCurve (F:=F) g₂ g₃)).symm)
    ρ.toAddMonoidHom.comp D.projC = (bettiPointCast (bettiComplexEq W F L)).toAddMonoidHom.comp betti.exp := by
  intro ρ
  rw [hexp]
  ext x
  symm
  change bettiPointCast (bettiComplexEq W F L)
    ((markedTransport (markedComplexCurve (F:=L) g₂ g₃)).symm (proj x)) = _
  rw [transportEq _ _ (markedComplexCurve (F:=F) g₂ g₃),hproj]
  rfl
#print axioms rankStopMassWindowCast
#print axioms rankStopMassWindowExp
end
end Q484.JointCrystal.ManyNodeVectorModel


