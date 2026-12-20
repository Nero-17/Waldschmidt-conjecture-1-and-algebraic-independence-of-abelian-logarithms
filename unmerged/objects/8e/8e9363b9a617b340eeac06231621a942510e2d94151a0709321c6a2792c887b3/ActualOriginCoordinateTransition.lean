import Q484.HeightFull.ActualOriginCoordinateNeg
import Q484.HeightFull.ActualOriginCoordinateSupply
import Q484.HeightFull.ActualVectorAtlasGroupOdd
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.Main Q484.Local Q484.Crystal
open scoped CategoryTheory.MonObj
namespace Q484.HeightFull
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option quotPrecheck false
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
local notation "O" => (e ⁻¹ᵁ U K 1)
local notation "N" => ((𝟙 A.variety)⁻¹).left

variable (odd : ∀ (y : A.pointsOver ℂ) (hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ (e ⁻¹ᵁ U K 1)),
    ∃ hn : (-y).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ (e ⁻¹ᵁ U K 1),
      ∀ j : Fin 3, j ≠ 1 → pivotRatios e 1 (-y) hn j = -pivotRatios e 1 y hy j)
include odd
set_option backward.isDefEq.respectTransparency false

variable (b : K)
local notation "V" => (actionPolarOpen e b)
local notation "I" => ((e ⁻¹ᵁ U K 2) ⊓ (actionPolarOpen e b) : A.variety.left.Opens)
theorem actualOriginTransitionOdd (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (n : (O).toScheme ⟶ (O).toScheme) (hn : n ≫ (O).ι = (O).ι ≫ N)
    (nv : (V).toScheme ⟶ (V).toScheme) (hv : nv ≫ (V).ι = (V).ι ≫ N)
    (ni : (I).toScheme ⟶ (I).toScheme) (hi : ni ≫ (I).ι = (I).ι ≫ N)
    (r : (I).toScheme ⟶ (V).toScheme) (hr : r ≫ (V).ι = (I).ι)
    (d : Γ((I).toScheme,⊤)) (hd : d * r.appTop (actionPolarParam e b) = 1) :
    nv.appTop (actionPolarParam e b) = -actionPolarParam e b ∧ ni.appTop d = -d := by
  let f := (vectorOpenLE A (actionPolarLe e b)).left
  have hf : f ≫ (O).ι = (V).ι := Scheme.homOfLE_ι _ (actionPolarLe e b)
  have eq : nv ≫ f = f ≫ n := by
    apply (cancel_mono (O).ι).mp
    erw [Category.assoc,hf,hv,Category.assoc,hn,← Category.assoc f (O).ι N,hf]
  have hs : nv.appTop (actionPolarParam e b) = -actionPolarParam e b := by
    change nv.appTop (f.appTop (-vectorOpenPivotRatio e 0)) = -(f.appTop (-vectorOpenPivotRatio e 0))
    erw [← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop,eq,Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply,actualOriginPivotNeg e odd he n hn,map_neg] <;> rfl
  refine ⟨hs,ActualVectorAtlas.oddTransition r ni nv ?_ _ d hd hs⟩
  apply (cancel_mono (V).ι).mp
  erw [Category.assoc,hr,hi,Category.assoc,hv,← Category.assoc r (V).ι N,hr] <;> rfl
#print axioms actualOriginTransitionOdd
end Q484.HeightFull




