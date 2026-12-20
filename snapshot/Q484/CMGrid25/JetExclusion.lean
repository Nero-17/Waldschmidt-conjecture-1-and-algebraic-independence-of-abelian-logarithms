import Q484.CMGrid25.Trace
import Q484.HeightGrid.JetTransport

namespace Q484.Signed
open Q484.HeightGrid Q484.Height Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial
variable {I J K : Type} [Field K] [CharZero K] [Finite I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem cm_trace_of_jet_exclusion (row col : J → I) (r : ℕ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (f : MvPolynomial (MarkIndex I J) ℚ)
    (a : MarkIndex I J → ℤ) (ha : aeval (fun j => (a j : ℂ)) f ≠ 0)
    {fp : K} (hf : fp = 0) (W : Submodule ℂ (MarkPower I J r))
    (Φ : MarkPower I J r →L[ℂ] ℂ) (L : ℕ) (radius : ℝ)
    (exclude : W ⊓ LinearMap.ker Φ.toLinearMap < W →
      ∀ y : (MarkParam I J → Fin L) → MarkPower I J r,
      (∀ i, y i ∈ W) → (∀ i, Φ (y i) = 0) →
      (∀ i, ‖gridTensor row col r U f a (some i) - y i‖ ≤ radius) → False) :
    Nonempty (TraceData fp W Φ (fun _ : Option (MarkParam I J → Fin L) => 1)
      (fun i => aeval (projectMarks (fullPoint a i)) f)
      (gridTensor row col r U f a) none radius) := by
  apply (trace_iff_grid_exclusion hf _ _ _ _ _ _ _).mpr
  intro strict near
  have hz : gridTensor row col r U f a (none : Option (MarkParam I J → Fin L)) = 0 := by
    rw [gridTensor_eq]
    change markedSample r U (fun j => (a j : ℂ)) -
      (aeval (fun j => (a j : ℂ)) f / aeval (fun j => (a j : ℂ)) f) •
        markedSample r U (fun j => (a j : ℂ)) = 0
    rw [div_self ha, one_smul, sub_self]
  choose y hy hnear using fun i => near (some i)
  refine exclude strict y (fun i => (hy i).1) (fun i => (hy i).2) ?_
  intro i
  simpa only [transformedSample, hz, smul_zero, sub_zero, one_smul] using hnear i

end Q484.Signed
