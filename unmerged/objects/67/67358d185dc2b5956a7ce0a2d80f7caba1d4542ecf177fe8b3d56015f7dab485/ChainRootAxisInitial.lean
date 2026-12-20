import Q484.SingleCrystal.ChainRootAxisBase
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
theorem chainRootAxisInitial {I : Type} (R : I → M.E.points) :
    ∃ z t : I → ℂ, (∀ i, restrictPoints M.E.total (fieldPointArrow K ℂ) (R i) = D.expV (z i,t i)) ∧
      ∀ i, M.E.project _ (restrictPoints M.E.total (fieldPointArrow K ℂ) (R i)) = D.projC (z i) := by
  choose x hx using fun i => D.lift (restrictPoints M.E.total (fieldPointArrow K ℂ) (R i))
  refine ⟨fun i => (x i).1, fun i => (x i).2, fun i => (hx i).symm, ?_⟩
  intro i
  exact (congrArg (M.E.project _) (hx i).symm).trans
    (markedArchExpProject M.E M.e M.s M.hs M.c g₂ D (x i).1 (x i).2)

include hcast in
theorem chainRootAxisInitialBase {I Z : Type} [AddCommGroup Z]
    (R : I → M.E.points) (π : I → Z →+ M.A.pointsOver F) (p : Z →+ (I → M.E.ambientPoints F))
    (πeq : ∀ i a, π i a = M.E.project _ (p a i))
    (P₀ : Z) (hp : ∀ i, p P₀ i = restrictPoints M.E.total (fieldPointArrow K F) (R i)) :
    ∃ z t : I → ℂ, (∀ i, restrictPoints M.E.total (fieldPointArrow K ℂ) (R i) = D.expV (z i,t i)) ∧
      (∀ i, M.E.project _ (restrictPoints M.E.total (fieldPointArrow K ℂ) (R i)) = D.projC (z i)) ∧
      ∀ i, complexPointEmbedding (markedShort g₂ g₃) F (φ (π i P₀)) = ρ (D.projC (z i)) := by
  obtain ⟨z,t,initial,proj⟩ := M.chainRootAxisInitial D R
  exact ⟨z,t,initial,proj,M.chainRootAxisBase D g₃ φ ρ hcast R z t initial π p πeq P₀ hp⟩

#print axioms chainRootAxisInitial
#print axioms chainRootAxisInitialBase
end
end Q484.JointCrystal.ManyNodeVectorModel
