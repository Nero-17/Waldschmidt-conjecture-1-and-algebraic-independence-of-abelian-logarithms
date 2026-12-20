import Q484.HeightFull.ActualBostCubicSupply
import Q484.HeightFull.ActualBostGeometricExtension
import Q484.HeightFull.ActualVectorAtlasGroupDense
import Q484.HeightFull.ActualAffineCoordinatePowers
import Q484.HeightFull.ActualBostCubicNonSplit
import Q484.HeightFull.ActualBostKernelExtension
import Q484.HeightFull.ActualVectorAtlasGeometry
import Q484.HeightFull.ActualBostChartNonSplit
import Q484.HeightFull.ActualBostCubicPath
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
open Q484.Geometry ActualVectorAtlas Q484.Crystal Q484.AddChange Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option quotPrecheck false
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (W : WeierstrassCurve.Affine K)
local notation "O₀" => (e ⁻¹ᵁ U K 2)
local notation "V₀" => (actionPolarOpen e W.a₆)
local notation "I₀" => (O₀ ⊓ V₀ : A.variety.left.Opens)
local notation "p₁" => (𝔸(Unit; (O₀).toScheme) ↘ (O₀).toScheme)
local notation "p₂" => (𝔸(Unit; (V₀).toScheme) ↘ (V₀).toScheme)

open MonoidalCategory CartesianMonoidalCategory SemiCartesianMonoidalCategory
open scoped CategoryTheory.Obj
theorem actualBostCubicDenseSupply (ha : IsAffineOpen V₀)
    (X : Over (Spec (.of K)))
    (π : X ⟶ A.variety) (unitMap : 𝟙_ (Over (Spec (.of K))) ⟶ X) (m : X ⊗ X ⟶ X) (n : X ⟶ X)
    (base : m ≫ π = (CartesianMonoidalCategory.fst X X ≫ π) * (CartesianMonoidalCategory.snd X X ≫ π))
    (comm : ComplexTest (fun p : (Over.mk (fieldSpecMap K ℂ)) ⟶ X ⊗ X =>
      plus m (p ≫ CartesianMonoidalCategory.fst X X) (p ≫ CartesianMonoidalCategory.snd X X) = plus m (p ≫ CartesianMonoidalCategory.snd X X) (p ≫ CartesianMonoidalCategory.fst X X)))
    (assoc : ComplexTest (fun p : (Over.mk (fieldSpecMap K ℂ)) ⟶ (X ⊗ X) ⊗ X =>
      let x := p ≫ CartesianMonoidalCategory.fst (X ⊗ X) X ≫ CartesianMonoidalCategory.fst X X
      let y := p ≫ CartesianMonoidalCategory.fst (X ⊗ X) X ≫ CartesianMonoidalCategory.snd X X
      let z := p ≫ CartesianMonoidalCategory.snd (X ⊗ X) X
      plus m (plus m x y) z = plus m x (plus m y z)))
    (unit : ComplexTest (fun p : (Over.mk (fieldSpecMap K ℂ)) ⟶ X => plus m (toUnit (Over.mk (fieldSpecMap K ℂ)) ≫ unitMap) p = p))
    (opp : ComplexTest (fun p : (Over.mk (fieldSpecMap K ℂ)) ⟶ X => plus m p (p ≫ n) = toUnit (Over.mk (fieldSpecMap K ℂ)) ≫ unitMap))
    (cover : O₀ ⊔ V₀ = ⊤)
    (L : Type) [Field L] [Algebra K L]
    [IsAlgClosed L] [Algebra.IsAlgebraic K L]
    (d : Γ((I₀).toScheme,⊤))
    (l : (I₀).toScheme ⟶ (O₀).toScheme) (r : (I₀).toScheme ⟶ (V₀).toScheme)
    (hl : l ≫ (O₀).ι = (I₀).ι) (hr : r ≫ (V₀).ι = (I₀).ι)
    (hd : d * r.appTop (actionPolarParam e W.a₆) = 1)
    (i : 𝔸(Unit; (O₀).toScheme) ⟶ X.left) (j : 𝔸(Unit; (V₀).toScheme) ⟶ X.left)
    (hi₀ : IsPullback p₁ i (O₀).ι π.left)
    (hj : IsPullback p₂ j (V₀).ι π.left)
    (glue : picGeoGlueFirst O₀ V₀ ≫ i = second O₀ V₀ d ≫ j)

  (o : Spec (.of K) ⟶ (V₀).toScheme)
  (ho : o ≫ (V₀).ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety).left)
  (add : ∀ (T : Over (Spec (.of K))) (z w : Γ(T.left,⊤)),
    actualBostKernelPoint π V₀ j hj o ho T (z+w) =
      plus m (actualBostKernelPoint π V₀ j hj o ho T z) (actualBostKernelPoint π V₀ j hj o ho T w))

    (compare : ∀ E : VectorExtension A, E.degree = 1 → actualBostLineComparison E L) :
    ActualBostCubicAtlas (A := A) e W.a₆ L := by
  obtain ⟨sm, sur, _, _, _, lf, qc, sep⟩ := ActualVectorAtlas.geometry A cover hi₀ hj
  rw [Over.w π] at lf qc sep
  haveI : Smooth X.hom := by rw [← Over.w π]; infer_instance
  obtain ⟨red, red₂, red₃⟩ := actualAffineCoordinatePowers X
  obtain ⟨group, commGroup, mon, mul, _, _⟩ :=
    installDense π unitMap m n base comm assoc unit opp
  exact actualBostCubicSupply (A := A) e W ha X π cover L d l r hl hr hd i j hi₀ hj glue o ho
    (fun T z w => (add T z w).trans (mul T _ _).symm) compare

#print axioms actualBostCubicDenseSupply
end Q484.HeightFull
