import Q484.HeightFull.ActualBostKernelAtZero
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineSpace
open MonoidalCategory CartesianMonoidalCategory Q484.Geometry ActualVectorAtlas
open Q484.Projection.ProjectiveChart Q484.Local Q484.AddChange Q484.AddSection
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1800000
set_option Elab.async false
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (a b : K)
theorem actualBostKernelVVV
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet a b))
    (h : (0 : A.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1)
    (pivot : pivotRatios e 1 (0 : A.pointsOver ℂ) h = ![0,1,0])
    (origin : Spec (.of K) ⟶ (actionPolarOpen e b).toScheme)
    (hh : origin ≫ (actionPolarOpen e b).ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety).left)
    {D E : Scheme.{0}} (r : E ⟶ D) (f : D ⟶ (actionPolarOpen e b).toScheme)
    (l c : Γ(D,⊤)) (z : Γ(E,⊤))
    (line : f.appTop ((vectorOpenLE A (actionPolarLe e b)).left.appTop (-vectorOpenPivotRatio e 2))
      = l * f.appTop (actionPolarParam e b) + c)
    (corr : ∃ y, z = r.appTop c * y) :
    ∀ t : Spec (.of K) ⟶ E, t ≫ r ≫ f = origin → t.appTop z = 0 := by
  refine actualBostKernelAtZeroValue e a b he image h pivot origin hh (r ≫ f)
    (r.appTop l) (r.appTop c) z ?_ corr
  rw [Scheme.Hom.comp_appTop]
  have H := congrArg r.appTop line
  rw [map_add, map_mul] at H
  exact H

#print axioms actualBostKernelVVV
end Q484.HeightFull

