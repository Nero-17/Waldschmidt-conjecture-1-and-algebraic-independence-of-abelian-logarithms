import Q484.HeightFull.ActualBostPointChart

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve Q484.Height
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option quotPrecheck false
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)
local notation "W" => (e ⁻¹ᵁ U K 2)
local notation "V" => (actionPolarOpen e b)
local notation "I₀" => (W ⊓ V : A.variety.left.Opens)

theorem actualBostPointChartOverlap (y : A.pointsOver ℂ)
    (hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ W)
    (X Y : ℂ) (coord : pivotRatios e 2 y hy = ![X,Y / 2,1]) (hn : Y ≠ 0)
    (hd : 1 - algebraMap K ℂ b * (-2/Y)^2 ≠ 0) :
    ∃ p : Spec (.of ℂ) ⟶ (I₀).toScheme,
      p ≫ (I₀).ι = y.toMul.left ∧
      let q := p ≫ (vectorOpenLE A (show I₀ ≤ V from inf_le_right)).left
      let f := (vectorOpenLE A (actionPolarLe e b)).left.appTop
      picGeoComplexRing (q.appTop (f (-vectorOpenPivotRatio e 0))) = -2*X/Y ∧
      picGeoComplexRing (q.appTop (f (-vectorOpenPivotRatio e 2))) = -2/Y ∧
      picGeoComplexRing (q.appTop (f (actionPolarDen e b))) = 1 - algebraMap K ℂ b * (-2/Y)^2 := by
  obtain ⟨h,hs,ht⟩ := actualBostPointChart e y hy X Y coord hn
  have he : ev (vectorOpenPoint A _ y h) (actionPolarDen e b) =
      1 - algebraMap K ℂ b * (-2/Y)^2 := by
    rw [actionPolarDen,map_sub,map_one,map_mul,map_pow,AlgHom.commutes,ht]
  have hv : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V :=
    (vectorOpenBasicEval A _ V (actionPolarDen e b) rfl y h).mp (he.symm ▸ hd)
  have hi : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ I₀ := ⟨hy,hv⟩
  refine ⟨(vectorOpenPoint A _ y hi).left, ?_, ?_⟩
  · exact congrArg (fun m => m.left) (vectorOpenPoint_fac A _ y hi)
  intro q f
  have value (a : Γ((vectorOpen A (e ⁻¹ᵁ U K 1)).left,⊤)) :
      picGeoComplexRing (q.appTop (f a)) = ev (vectorOpenPoint A _ y h) a := by
    change ev ((vectorOpenPoint A _ y hi ≫ vectorOpenLE A (show I₀ ≤ V from inf_le_right)) ≫
      vectorOpenLE A (actionPolarLe e b)) a = _
    rw [vectorOpenPoint_le,vectorOpenPoint_le]
  exact ⟨(value _).trans hs,(value _).trans ht,(value _).trans he⟩

#print axioms actualBostPointChartOverlap
end Q484.HeightFull
