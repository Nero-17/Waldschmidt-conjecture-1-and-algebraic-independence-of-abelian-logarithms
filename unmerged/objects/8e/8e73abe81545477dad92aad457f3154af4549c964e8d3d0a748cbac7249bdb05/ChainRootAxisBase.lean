import Q484.SingleCrystal.ChainNodeArchGridsEmbed
import Q484.HeightFull.MarkedArchChange
import Q484.HeightFull.MarkedArchExpProject
namespace Q484.JointCrystal.ManyNodeVectorModel
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division Q484.Height Q484.HeightGrid WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {K F : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field F] [NumberField F]
    [Algebra K F] [Algebra F ℂ] [IsScalarTower K F ℂ]
    (M : ManyNodeVectorModel K) {g₂ : K} (D : MarkedArchClassical M.E M.e M.s M.c g₂)
    (g₃ : K) (φ : M.A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
set_option quotPrecheck false
variable (ρ : M.A.pointsOver ℂ ≃+ Point (((markedShort g₂ g₃).baseChange F).baseChange ℂ))
    (hcast : ∀ y, ρ (restrictPoints M.A.variety (changeArrow (IsScalarTower.toAlgHom K F ℂ)) y) =
      complexPointEmbedding (markedShort g₂ g₃) F (φ y))
include hcast in
theorem chainRootAxisBase {I Z : Type} [AddCommGroup Z]
    (R : I → M.E.points) (z t : I → ℂ)
    (hR : ∀ i, restrictPoints M.E.total (fieldPointArrow K ℂ) (R i) = D.expV (z i,t i))
    (π : I → Z →+ M.A.pointsOver F) (p : Z →+ (I → M.E.ambientPoints F))
    (πeq : ∀ i a, π i a = M.E.project _ (p a i))
    (P₀ : Z) (hp : ∀ i, p P₀ i = restrictPoints M.E.total (fieldPointArrow K F) (R i)) :
    ∀ i, complexPointEmbedding (markedShort g₂ g₃) F (φ (π i P₀)) = ρ (D.projC (z i)) := by
  intro i
  have step : restrictPoints M.E.total (changeArrow (IsScalarTower.toAlgHom K F ℂ)) (p P₀ i) = D.expV (z i,t i) :=
    (congrArg (restrictPoints M.E.total (changeArrow (IsScalarTower.toAlgHom K F ℂ))) (hp i)).trans
      ((markedArchIncl M.E.total (IsScalarTower.toAlgHom K F ℂ) (R i)).trans (hR i))
  have natural : restrictPoints M.A.variety (changeArrow (IsScalarTower.toAlgHom K F ℂ)) (M.E.project _ (p P₀ i)) =
      M.E.project _ (restrictPoints M.E.total (changeArrow (IsScalarTower.toAlgHom K F ℂ)) (p P₀ i)) :=
    Additive.toMul.injective (Category.assoc (changeArrow (IsScalarTower.toAlgHom K F ℂ)) (p P₀ i).toMul M.E.projection).symm
  exact (hcast _).symm.trans (congrArg ρ
    ((congrArg (restrictPoints M.A.variety (changeArrow (IsScalarTower.toAlgHom K F ℂ))) (πeq i P₀)).trans
      (natural.trans ((congrArg (M.E.project _) step).trans
        (markedArchExpProject M.E M.e M.s M.hs M.c g₂ D (z i) (t i))))))
#print axioms chainRootAxisBase
end
end Q484.JointCrystal.ManyNodeVectorModel



