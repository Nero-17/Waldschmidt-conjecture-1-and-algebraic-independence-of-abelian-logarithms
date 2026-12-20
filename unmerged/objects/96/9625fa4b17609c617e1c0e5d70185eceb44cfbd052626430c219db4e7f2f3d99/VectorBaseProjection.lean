import Q484.HeightComplex.VectorOrbitPackage
import Q484.HeightComplex.SchemeGridBase
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.Height.MarkedProjectionData
open Q484.Height Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {K F : Type} [Field K] [Field F] [Algebra K F] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) (deg : E.degree = 1)
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (s : ∀ k, standardObject A e k ⟶ E.total)
    (hs : ∀ k, s k ≫ E.projection = standardMap A e k)
    (c : Fin E.degree → K) (hc : c ≠ 0) (k : Fin E.degree) (σ : F →ₐ[K] ℂ)
    {I : Type} [CharZero F] {G H : Over (Spec (.of K))}
    [GrpObj G] [IsCommMonObj G] [GrpObj H] [IsCommMonObj H]
    (f : I → (G ⟶ E.total)) [∀ i, IsMonHom (f i)]
    (p : H ⟶ A.variety) [IsMonHom p]
local notation "Src" => schemePoints G (Over.mk (fieldSpecMap K F))
local notation "Tgt" => schemePoints H (Over.mk (fieldSpecMap K F))

open WeierstrassCurve.Affine
theorem vectorBaseProjection [DecidableEq F] [Algebra F ℂ] [IsScalarTower K F ℂ]
    {J : I → Type} (D : MarkedProjectionData G H F J)
    (hf : ∀ i, f i ≫ E.projection = D.baseMap i ≫ p)
    (aff : Tgt →+ Point (D.curve.baseChange F))
    (ψ : Point ((D.curve.baseChange F).baseChange ℂ) ≃+ A.pointsOver ℂ)
    (compat : ∀ x, ψ (complexPointEmbedding D.curve F (aff x)) =
      restrictPoints A.variety (changeArrow (IsScalarTower.toAlgHom K F ℂ)) (mapFieldPoints p x))
    (u : ℂ →+ Point ((D.curve.baseChange F).baseChange ℂ))
    (z t : I → ℂ) (expV : (ℂ × ℂ) →+ E.ambientPoints ℂ)
    (projV : ∀ a b, E.project _ (expV (a,b)) = ψ (u a)) (x : Src)
    (expP : ∀ i, gridVectorHom E f (restrictPoints E.total
      (changeArrow (IsScalarTower.toAlgHom K F ℂ))) i x = expV (z i,t i)) :
    ∀ i, complexPointEmbedding D.curve F (aff (D.base x i)) = u (z i) := by
  intro i
  apply ψ.injective
  rw [compat,← projV (z i) (t i),← expP]
  have hp : E.project _ (mapFieldPoints (f i) x) = mapFieldPoints p (D.base x i) := by
    apply Additive.toMul.injective
    change (x.toMul ≫ f i) ≫ E.projection = (x.toMul ≫ D.baseMap i) ≫ p
    rw [Category.assoc,hf,Category.assoc]
  rw [← hp]
  exact congrArg Additive.ofMul (Category.assoc (changeArrow (IsScalarTower.toAlgHom K F ℂ))
    (mapFieldPoints (f i) x).toMul E.projection).symm
#print axioms vectorBaseProjection
end Q484.HeightFull
