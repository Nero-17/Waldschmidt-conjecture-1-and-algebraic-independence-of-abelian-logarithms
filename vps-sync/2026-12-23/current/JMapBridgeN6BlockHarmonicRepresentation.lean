import JMapBridgeN6BlockKernelSplit
import JMapBridgeN6WeakBlockDistance
import JMapBridgeN6FiniteSectionImageClosed
import JMapBridgeN6BlockKernelClosedCriterion
import JMapBridgeN6BlockGeneratorDensity

namespace Q484.PackSeven
open Q484.Projection MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 2000000

/- N6Kodaira, TeX 854. In n6BlockChartJet apply this to the weak remainder
from n6WeakLaplacianCorrection with the same μ, Jlp and value used by
n6DirectCorrectionJet. Supply the actual core adjunction, dense inclusion,
finite invariant blocks, approximation and closedSec on each block. -/
theorem n6BlockHarmonicRepresentation {I E U X Sec κ : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [MeasurableSpace X]
    [AddCommGroup Sec] [Module ℝ Sec] [FiniteDimensional ℝ Sec]
    (D A : I → E →ₗ[ℝ] E)
    (adj : ∀ i (u v : E), ⟪D i u, v⟫_ℝ = ⟪u, A i v⟫_ℝ)
    (ιU : E →ₗᵢ[ℝ] U) (denseU : DenseRange ιU)
    (V : κ → Submodule ℝ E) [∀ i, FiniteDimensional ℝ (V i)]
    (approx : ∀ x : E, ∀ ε : ℝ, 0 < ε → ∃ i, ∃ v ∈ V i, ‖x - v‖ < ε)
    (μ : Measure X) (Jlp : U →ₗᵢ[ℝ] Lp ℂ 2 μ) (value : Sec →ₗ[ℝ] (X → ℂ))
    (closedSec : ∀ i, ∀ w ∈ V i, (∀ j, D j w = 0) →
      ∃ sec : Sec, n6LpRep Jlp (ιU w) (value sec)) :
    let P : E →ₗ[ℝ] E := ∑ i, (A i).comp (D i)
    (∀ i, ∀ v ∈ V i, P v ∈ V i) →
    ∀ x : U, (∀ v, ⟪x, ιU (P v)⟫_ℝ = 0) → ∃ sec : Sec, n6LpRep Jlp x (value sec) := by
  intro P stable x weak
  have symm : P.IsSymmetric := (n6CoreLaplacianSymmetry D A adj).2.2.1
  have gen := (n6BlockGeneratorDensity ιU denseU V approx).1
  have blocks := n6BlockKernelClosedCriterion D A adj ιU μ Jlp value V closedSec
  have closed := n6FiniteSectionImageClosed μ Jlp value
  change x ∈ {u : U | ∃ sec : Sec, n6LpRep Jlp u (value sec)}
  rw [← closed.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨_,⟨v,hv,rfl⟩,near⟩ := Metric.mem_closure_iff.mp (gen x) ε hε
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hv
  obtain ⟨w,hw,y,_,ker,split,orth⟩ := n6BlockKernelSplit P symm (V i) (stable i) v hi
  refine ⟨ιU w, blocks i ⟨w,⟨hw,LinearMap.mem_ker.mpr ker⟩,rfl⟩,?_⟩
  rw [dist_eq_norm] at near ⊢
  exact (n6WeakBlockDistance ιU P x v w y (weak y) split orth).trans_lt near

#print axioms n6BlockHarmonicRepresentation
end Q484.PackSeven
