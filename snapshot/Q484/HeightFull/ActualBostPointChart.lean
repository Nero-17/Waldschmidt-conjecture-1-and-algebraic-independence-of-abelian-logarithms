import Q484.HeightFull.ActionPolarParam
import Q484.HeightFull.ActualBostPointValue

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve Q484.Height
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]

theorem actualBostPointChart (y : A.pointsOver ℂ)
    (hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
    (X Y : ℂ) (coord : pivotRatios e 2 y hy = ![X,Y / 2,1]) (hn : Y ≠ 0) :
    ∃ h : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1,
      ev (vectorOpenPoint A _ y h) (-vectorOpenPivotRatio e 0) = -2*X/Y ∧
      ev (vectorOpenPoint A _ y h) (-vectorOpenPivotRatio e 2) = -2/Y := by
  have hc (k : Fin 3) (hk : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K k) (j : Fin 3) :
      pivotRatios e k y hk j = affineCoord (y.toMul.left ≫ e) k hk j :=
    chartEval e k y.toMul hk j
  have h : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1 := by
    apply (affineCoord_ne (y.toMul.left ≫ e) 2 hy 1).mp
    rw [← hc 2 hy 1, coord]
    exact div_ne_zero hn (by norm_num)
  have hmul (j : Fin 3) : pivotRatios e 2 y hy j = Y / 2 * pivotRatios e 1 y h j := by
    have h1 : pivotRatios e 2 y hy 1 = Y / 2 := by rw [coord]; rfl
    rw [← h1, hc, hc, hc, affineCoord_mul (y.toMul.left ≫ e) 2 1 hy h j]
  refine ⟨h,?_,?_⟩
  · rw [vectorOpenPivot e _ y (vectorOpenPoint_fac A _ y h) h]
    have hx := hmul 0
    rw [coord] at hx
    change X = Y / 2 * pivotRatios e 1 y h 0 at hx
    apply (eq_div_iff hn).mpr
    linear_combination 2 * hx
  · rw [vectorOpenPivot e _ y (vectorOpenPoint_fac A _ y h) h]
    have ht := hmul 2
    rw [coord] at ht
    change 1 = Y / 2 * pivotRatios e 1 y h 2 at ht
    apply (eq_div_iff hn).mpr
    linear_combination 2 * ht

#print axioms actualBostPointChart
end Q484.HeightFull
