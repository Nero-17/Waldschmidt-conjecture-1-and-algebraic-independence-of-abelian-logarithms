import Q484.HeightFull.ActualOriginCoordinateStable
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
theorem actualPolarLawLiftBoth (he : e ≫ projection (Fin 3) K = A.variety.hom)
    :
    ∃ nv : (V).toScheme ⟶ (V).toScheme,
      nv ≫ (V).ι = (V).ι ≫ N ∧ nv.appTop (actionPolarParam e b) = -actionPolarParam e b := by
  have hr : Set.range ((V).ι ≫ N) ⊆ Set.range (V).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    have hx : (V).ι x ∈ N ⁻¹ᵁ (V) := by
      rw [actualPolarStable e odd b]
      exact x.property
    exact hx
  let nv := IsOpenImmersion.lift (V).ι _ hr
  have hv : nv ≫ (V).ι = (V).ι ≫ N := IsOpenImmersion.lift_fac _ _ hr
  have hO : (O) ≤ N ⁻¹ᵁ (O) := by
    apply vectorOpenComplexLE A
    intro y hy
    obtain ⟨hny,_⟩ := odd y hy
    have hh : y.toMul ≫ (𝟙 A.variety)⁻¹ = (-y).toMul := by
      have h := map_neg (restrictPoints A.variety y.toMul) (Additive.ofMul (𝟙 A.variety))
      change Additive.ofMul (y.toMul ≫ (𝟙 A.variety)⁻¹) = Additive.ofMul (y.toMul ≫ 𝟙 A.variety)⁻¹ at h
      rw [Category.comp_id] at h
      exact Additive.ofMul.injective h
    rw [← hh] at hny
    exact hny
  have rn : Set.range ((O).ι ≫ N) ⊆ Set.range (O).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    exact hO (show (O).ι x ∈ (O) from x.property)
  let n := IsOpenImmersion.lift (O).ι _ rn
  have hn : n ≫ (O).ι = (O).ι ≫ N := IsOpenImmersion.lift_fac _ _ rn
  let f := (vectorOpenLE A (actionPolarLe e b)).left
  have hf : f ≫ (O).ι = (V).ι := Scheme.homOfLE_ι _ (actionPolarLe e b)
  have eq : nv ≫ f = f ≫ n := by
    apply (cancel_mono (O).ι).mp
    erw [Category.assoc,hf,hv,Category.assoc,hn,← Category.assoc f (O).ι N,hf]
  have hs : nv.appTop (actionPolarParam e b) = -actionPolarParam e b := by
    change nv.appTop (f.appTop (-vectorOpenPivotRatio e 0)) = -(f.appTop (-vectorOpenPivotRatio e 0))
    erw [← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop,eq,Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply,actualOriginPivotNeg e odd he n hn,map_neg]
    rfl
  exact ⟨nv,hv,hs⟩
#print axioms actualPolarLawLiftBoth
end Q484.HeightFull

