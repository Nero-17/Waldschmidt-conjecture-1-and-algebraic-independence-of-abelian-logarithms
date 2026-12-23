import JMapBridgeN6CoreLaplacianSymmetry
import JMapBridgeN6LpChartEnergy

namespace Q484.PackSeven
open MeasureTheory
open scoped InnerProductSpace

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D A : I → E →ₗ[ℝ] E)
    (adj : ∀ i (u v : E), ⟪D i u, v⟫_ℝ = ⟪u, A i v⟫_ℝ)

include adj in
theorem n6CoreKernelIffClosed :
    let P : E →ₗ[ℝ] E := ∑ i, (A i).comp (D i)
    ∀ u : E, P u = 0 ↔ ∀ i, D i u = 0 := by
  intro P u
  obtain ⟨point,pair,_,_⟩ := n6CoreLaplacianSymmetry D A adj
  constructor
  · intro hu i
    have total : (∑ j, ‖D j u‖ ^ 2) = 0 := by
      have h : ⟪u,P u⟫_ℝ = ∑ j, ⟪D j u,D j u⟫_ℝ := pair u u
      rw [hu,inner_zero_right] at h
      simpa only [real_inner_self_eq_norm_sq] using h.symm
    have le : ‖D i u‖ ^ 2 ≤ 0 :=
      (Finset.single_le_sum (f := fun j => ‖D j u‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq total
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm le (sq_nonneg _)))
  · intro h
    exact (point u).trans (Finset.sum_eq_zero fun j _ => by rw [h j,map_zero])

/- N6Kodaira, line 854. Instantiate E,D,A,adj by the smooth core,
   derivatives, formal adjoints and integration by parts used in
   n6WeakLaplacianCorrection. Use the actual blocks V of n6BlockChartJet.
   Supply the completion ιU, measure μ, isometry Jlp and section values
   of n6DirectCorrectionJet. Discharge closedSec by identifying closed
   smooth vectors on each block with actual sections. The weak residual
   still needs the geometric block approximation or sampling argument
   before applying this inclusion to the direct correction step. -/
include adj in
theorem n6BlockKernelClosedCriterion {U X Sec : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [MeasurableSpace X]
    [AddCommGroup Sec] [Module ℝ Sec]
    (ιU : E →ₗᵢ[ℝ] U) (μ : Measure X) (Jlp : U →ₗᵢ[ℝ] Lp ℂ 2 μ)
    (value : Sec →ₗ[ℝ] (X → ℂ)) {κ : Type*} (V : κ → Submodule ℝ E)
    (closedSec : ∀ i, ∀ w ∈ V i, (∀ j, D j w = 0) →
      ∃ sec : Sec, n6LpRep Jlp (ιU w) (value sec)) :
    let P : E →ₗ[ℝ] E := ∑ i, (A i).comp (D i)
    ∀ i, ιU '' (↑(V i ⊓ LinearMap.ker P) : Set E) ⊆
      {x : U | ∃ sec : Sec, n6LpRep Jlp x (value sec)} := by
  intro P i
  rintro _ ⟨w,hw,rfl⟩
  have h : P w = 0 := LinearMap.mem_ker.mp hw.2
  exact closedSec i w hw.1 ((n6CoreKernelIffClosed D A adj w).mp h)

#print axioms n6CoreKernelIffClosed
#print axioms n6BlockKernelClosedCriterion
end Q484.PackSeven
