import Q484.HeightFull.ActualOriginCoordinateSupply
import Q484.HeightFull.ActualVectorAtlasGroupOdd
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.Main Q484.Local Q484.Crystal
open scoped CategoryTheory.MonObj Classical
namespace Q484.HeightFull
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option quotPrecheck false
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
local notation "O" => (e ⁻¹ᵁ U K 1)
local notation "N" => ((𝟙 A.variety)⁻¹).left

variable (odd : ∀ (y : A.pointsOver ℂ) (hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ (e ⁻¹ᵁ U K 1)),
    ∃ hn : (-y).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ (e ⁻¹ᵁ U K 1),
      ∀ j : Fin 3, j ≠ 1 → pivotRatios e 1 (-y) hn j = -pivotRatios e 1 y hy j)
include odd
set_option backward.isDefEq.respectTransparency true

theorem actualOriginPivotNeg (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (n : (O).toScheme ⟶ (O).toScheme) (hn : n ≫ (O).ι = (O).ι ≫ N) :
    n.appTop (-vectorOpenPivotRatio e 0) = -(-vectorOpenPivotRatio e 0) := by
  let T := vectorOpen A O
  letI : Algebra K Γ((O).toScheme,⊤) := vectorOpenAlgebra T
  haveI := Q484.Projection.abelian_integral A
  haveI : IsAffine T.left := hyperplane_affine e 1
  haveI : Algebra.FiniteType K Γ((O).toScheme,⊤) :=
    ⟨⟨{-(O).topIso.inv (hyperplaneEq e 1 0),-(O).topIso.inv (hyperplaneEq e 1 2)},
      by simp only [Finset.coe_insert,Finset.coe_singleton]; exact vectorOriginTopGen A e he⟩⟩
  apply vectorPlaneSeparate (K := K)
  intro v
  obtain ⟨x,hx⟩ := vectorPlaneEval T v
  let y : A.pointsOver ℂ := Additive.ofMul (x ≫ vectorOpenMap A O)
  have hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O := (x.left (⊥ : PrimeSpectrum ℂ)).property
  obtain ⟨hm,hp⟩ := odd y hy
  have hh : y.toMul ≫ (𝟙 A.variety)⁻¹ = (-y).toMul := by
    have h := map_neg (restrictPoints A.variety y.toMul) (Additive.ofMul (𝟙 A.variety))
    change Additive.ofMul (y.toMul ≫ (𝟙 A.variety)⁻¹) = Additive.ofMul (y.toMul ≫ 𝟙 A.variety)⁻¹ at h
    rw [Category.comp_id] at h
    exact Additive.ofMul.injective h
  have hw : n ≫ ((O).ι ≫ A.variety.hom) = (O).ι ≫ A.variety.hom := by
    rw [← Category.assoc,hn,Category.assoc,Over.w]
  let nn : T ⟶ T := Over.homMk n hw
  have hnx : (x ≫ nn) ≫ vectorOpenMap A O = (-y).toMul := by
    rw [← hh,Category.assoc]
    exact Over.OverMorphism.ext (by change x.left ≫ n ≫ (O).ι = (x.left ≫ (O).ι) ≫ N; erw [hn,Category.assoc] <;> rfl)
  refine (hx (n.appTop (-vectorOpenPivotRatio e 0))).symm.trans ?_
  refine Eq.trans (vectorOpenPivot e (x ≫ nn) (-y) hnx hm 0) ?_
  refine Eq.trans ?_ (map_neg v (-vectorOpenPivotRatio e 0)).symm
  refine Eq.trans ?_ (congrArg Neg.neg ((hx (-vectorOpenPivotRatio e 0)).symm.trans
    (vectorOpenPivot e x y rfl hy 0))).symm
  rw [hp 0 (by decide)]
#print axioms actualOriginPivotNeg
end Q484.HeightFull
