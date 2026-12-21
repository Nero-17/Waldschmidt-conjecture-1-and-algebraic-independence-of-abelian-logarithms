import Q484.AddChange.Pivot
import Q484.Main.EvalNonzero
import Q484.Projection.ProjectiveChartRatio

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddGraph
open Q484.Projection.ProjectiveChart
namespace Q484.AddChange
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {K F I : Type} [Field K] [Field F] [Algebra K F]
    {A : AbelianVariety K} (e : A.variety.left ⟶ space I K) (i k : I)
    (y : A.pointsOver F) (hi : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i)
    (hk : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K k)

theorem pivotRatios_diag : pivotRatios e i y hi i = 1 := by
  unfold pivotRatios
  rw [chartEval e i y.toMul hi, ratio_diag, map_one]
  unfold sectionValue
  rw [map_one, map_one]

theorem pivotRatios_change (j : I) :
    pivotRatios e i y hi k * pivotRatios e k y hk j = pivotRatios e i y hi j := by
  unfold pivotRatios
  rw [chartEval e i y.toMul hi k, chartEval e k y.toMul hk j, chartEval e i y.toMul hi j]
  have ho : (y.toMul.left ≫ e) (⊥ : PrimeSpectrum F) ∈ overlap K i k := by
    rw [overlap_eq]
    exact ⟨hi, hk⟩
  have hm (a b : Γ(space I K, overlap K i k)) :
      sectionValue _ (a * b) (y.toMul.left ≫ e) ho =
        sectionValue _ a (y.toMul.left ≫ e) ho * sectionValue _ b (y.toMul.left ≫ e) ho := by
    unfold sectionValue
    rw [map_mul, map_mul]
  have h := congrArg (fun s : Γ(space I K, overlap K i k) =>
    sectionValue (overlap K i k) s (y.toMul.left ≫ e) ho) (ratio_transition K i k j)
  rw [hm] at h
  unfold ratioRes at h
  rw [Q484.Main.eval_restrict, Q484.Main.eval_restrict, Q484.Main.eval_restrict] at h
  exact h.symm

include hk in
theorem pivotRatios_ne_zero : pivotRatios e i y hi k ≠ 0 := by
  intro hz
  have h := pivotRatios_change e i k y hi hk i
  rw [hz, zero_mul, pivotRatios_diag] at h
  exact zero_ne_one h

end
end Q484.AddChange
