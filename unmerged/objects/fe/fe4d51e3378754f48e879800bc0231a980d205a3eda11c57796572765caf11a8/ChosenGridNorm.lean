import Q484.HeightGrid.JetTransport
import Q484.HeightGrid.ArchMass
namespace Q484.HeightGrid.Direct
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]
variable (row col : J → I) (r : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
  (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)

def gridFrameNorm (U : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  1 + ‖U.det‖ + ∑ i, ∑ j, ‖U i j‖

theorem gridFrameNorm_bound (L : ℕ) (hL : 1 ≤ L) (x : MarkIndex I J → ℂ)
    (hx : ∀ i, ‖x i‖ ≤ (L:ℝ)) :
    ‖markedSample r U x‖ ≤ (gridFrameNorm U * L)^(2*r) := by
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have h0 : 1 ≤ gridFrameNorm U := by unfold gridFrameNorm; exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (norm_nonneg _)) (by positivity)
  have h1 := le_mul_of_one_le_right (zero_le_one.trans h0) hl
  have hrow (i : Fin 2) : ∑ j, ‖U i j‖ ≤ gridFrameNorm U := by
    unfold gridFrameNorm
    exact (Finset.single_le_sum (f := fun i => ∑ j, ‖U i j‖) (fun _ _ => by positivity) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (by positivity))
  have entry (i j : Fin 2) : ‖U i j‖ ≤ gridFrameNorm U * L :=
    (Finset.single_le_sum (f := fun j => ‖U i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans ((hrow i).trans h1)
  have raw (c : Col I J) : ‖rawFrame U 1 x c‖ ≤ gridFrameNorm U * L := by
    cases c with
    | scalar => exact (show ‖U.det‖ ≤ gridFrameNorm U by unfold gridFrameNorm; exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by norm_num)) (by positivity)).trans h1
    | center j => exact (hx _).trans (le_mul_of_one_le_left (by positivity) h0)
    | fixed i j => exact entry i j
    | moving i j => simpa [rawFrame] using entry i j
    | log i a =>
      simp only [rawFrame,mul_one,Matrix.mulVec,dotProduct]
      refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (hrow a) (by positivity)))
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hx _) (norm_nonneg _))
  have hpos : 0 ≤ gridFrameNorm U := zero_le_one.trans h0
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun w => ?_
  rw [markedSample,pureCoordinates,norm_prod]
  simpa using Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ => norm_nonneg (rawFrame U 1 x (w i))) (fun i _ => raw (w i))

def chosenGridBound (L : ℕ) : ℝ :=
  (gridFrameNorm U * L)^(2*r) + nodeMass (Algebra.ofId ℚ ℂ) 1 f * (L:ℝ)^f.totalDegree /
    ‖aeval (fun i => (a i : ℂ)) f‖ * ‖markedSample r U (fun i => (a i : ℂ))‖ + 1

set_option maxHeartbeats 1200000 in
theorem chosenGridNorm (t d k : ℕ) {radius : ℝ} (hr : radius = ((2:ℝ)^(k^4))⁻¹) :
    0 ≤ chosenGridBound r U f a (t*d+1) ∧
    ∀ j : MarkParam I J → Fin (t*d+1), ‖gridTensor row col r U f a (some j)‖ + radius ≤ chosenGridBound r U f a (t*d+1) := by
  have hn := nodeMass_pos₀ (Algebra.ofId ℚ ℂ) 1 f
  constructor
  · unfold chosenGridBound gridFrameNorm
    positivity
  intro j
  rw [gridTensor_eq,chosenGridBound]
  refine add_le_add ((norm_sub_le _ _).trans (add_le_add (gridFrameNorm_bound r U _ (Nat.succ_pos (t*d)) _ ?_) ?_)) ?_
  · intro i
    change ‖((j (.inl i)).val : ℂ)‖ ≤ _
    rw [Complex.norm_natCast]
    exact_mod_cast (j (.inl i)).isLt.le
  · rw [norm_smul,norm_div]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (norm_nonneg _)) (norm_nonneg _)
    refine le_trans ?_ (nodeMass_scale (Algebra.ofId ℚ ℂ) _ (Nat.succ_pos (t*d)) f le_rfl)
    have eq : aeval (projectMarks (fullPoint a (some j))) f =
        (Algebra.ofId ℚ ℂ) (eval (fun i => gridNode ℚ (j (.inl i))) f) := by
      rw [← aeval_eq_eval]
      change _ = ((Algebra.ofId ℚ ℂ).comp (aeval _)) f
      congr 1
      ext i
      simp [gridNode,projectMarks,fullPoint,Q484.Criterion.gridPoint]
    rw [eq]
    exact nodeMass_bound _ _ _ _
  · rw [hr]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

#print axioms chosenGridNorm
end
end Q484.HeightGrid.Direct
