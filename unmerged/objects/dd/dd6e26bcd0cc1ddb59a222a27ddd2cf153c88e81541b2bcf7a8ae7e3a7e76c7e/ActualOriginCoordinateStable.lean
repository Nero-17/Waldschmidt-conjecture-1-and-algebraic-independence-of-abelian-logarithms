import Q484.HeightFull.ActualOriginCoordinateSupply
import Q484.HeightFull.ActualVectorAtlasGroupOdd
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.Main Q484.Local Q484.Crystal
open scoped CategoryTheory.MonObj
namespace Q484.HeightFull
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 380000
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

theorem actualPolarStable (b : K) :
    N ⁻¹ᵁ (actionPolarOpen e b) = actionPolarOpen e b := by
  have ht (y : A.pointsOver ℂ) (hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b) :
      (-y).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b := by
    have h := actionPolarLe e b hy
    obtain ⟨hn,hp⟩ := odd y h
    have d := (vectorOpenBasicEval A O (actionPolarOpen e b) (actionPolarDen e b) rfl y h).mpr hy
    apply (vectorOpenBasicEval A O (actionPolarOpen e b) (actionPolarDen e b) rfl (-y) hn).mp
    rw [actionPolarDen,map_sub,map_one,map_mul,map_pow,AlgHom.commutes,
      vectorOpenPivot e _ y (vectorOpenPoint_fac A _ y h) h] at d
    rw [actionPolarDen,map_sub,map_one,map_mul,map_pow,AlgHom.commutes,
      vectorOpenPivot e _ (-y) (vectorOpenPoint_fac A _ (-y) hn) hn,hp 2 (by decide),neg_sq]
    exact d
  have hh (y : A.pointsOver ℂ) : y.toMul ≫ (𝟙 A.variety)⁻¹ = (-y).toMul := by
    have h := map_neg (restrictPoints A.variety y.toMul) (Additive.ofMul (𝟙 A.variety))
    change Additive.ofMul (y.toMul ≫ (𝟙 A.variety)⁻¹) = Additive.ofMul (y.toMul ≫ 𝟙 A.variety)⁻¹ at h
    rw [Category.comp_id] at h
    exact Additive.ofMul.injective h
  apply le_antisymm
  · apply vectorOpenComplexLE A
    intro y hy
    have hn : (-y).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b := by
      rw [← hh y]
      exact hy
    simpa only [neg_neg] using ht (-y) hn
  · apply vectorOpenComplexLE A
    intro y hy
    have hn := ht y hy
    rw [← hh y] at hn
    exact hn

#print axioms actualPolarStable
end Q484.HeightFull

