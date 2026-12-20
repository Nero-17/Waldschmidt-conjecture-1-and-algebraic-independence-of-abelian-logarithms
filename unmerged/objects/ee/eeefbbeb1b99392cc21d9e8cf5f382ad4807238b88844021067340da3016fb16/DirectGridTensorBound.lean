import Q484.SignedFull.DirectNetworkBudget
import Q484.HeightGrid.ArchMass

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor MvPolynomial
open scoped Classical
set_option maxHeartbeats 2200000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem gridTensorBound (row col : J → I) (r : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    {C : ℝ} (hC : 1 ≤ C) (hU : ∀ i j, ‖U i j‖ ≤ C) (hd : ‖U.det‖ ≤ C)
    {L : ℕ} (hl : 1 ≤ L) (i : MarkParam I J → Fin L) :
    ‖gridTensor row col r U f a (some i)‖ ≤
      (2*C*(L:ℝ))^(2*r) +
      (nodeMass (AlgHom.id ℚ ℂ) 1 (MvPolynomial.map (algebraMap ℚ ℂ) f) *
        (L:ℝ)^(MvPolynomial.map (algebraMap ℚ ℂ) f).totalDegree /
        ‖aeval (fun j => (a j : ℂ)) f‖) * ‖markedSample r U (fun j => (a j : ℂ))‖ := by
  let z := projectMarks (fullPoint a (some i))
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast hl
  have h₀ : 0 ≤ C := zero_le_one.trans hC
  have hz (j) : ‖z j‖ ≤ (L:ℝ) := by
    change ‖((i (.inl j)).val : ℂ)‖ ≤ _
    rw [Complex.norm_natCast]
    exact_mod_cast (i (.inl j)).isLt.le
  have hC' : C ≤ 2*C*(L:ℝ) :=
    (show C ≤ 2*C by linarith).trans (le_mul_of_one_le_right (by positivity) hL)
  have hL' : (L:ℝ) ≤ 2*C*(L:ℝ) := le_mul_of_one_le_left (by positivity) (by linarith)
  have raw (w : Col I J) : ‖rawFrame U 1 z w‖ ≤ 2*C*(L:ℝ) := by
    cases w with
    | scalar => exact hd.trans hC'
    | center j => exact (hz _).trans hL'
    | fixed i j => exact (hU i j).trans hC'
    | moving i j => simpa only [rawFrame,Matrix.mul_one] using (hU i j).trans hC'
    | log j b =>
      simp only [rawFrame, Matrix.mul_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul]
      have h (u : Fin 2) := mul_le_mul (hU b u) (hz (.inl (j,u))) (norm_nonneg _) h₀
      exact (add_le_add (h 0) (h 1)).trans (by ring_nf; exact le_rfl)
  have hs : ‖markedSample r U z‖ ≤ (2*C*(L:ℝ))^(2*r) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (2*C*(L:ℝ))^(2*r))).mpr
    intro w
    change ‖∏ j, rawFrame U 1 z (w j)‖ ≤ _
    rw [norm_prod]
    simpa using Finset.prod_le_prod₀ (s := Finset.univ)
      (fun j _ => norm_nonneg (rawFrame U 1 z (w j))) (fun j _ => raw (w j))
  have hf := (nodeMass_bound (AlgHom.id ℚ ℂ) L (MvPolynomial.map (algebraMap ℚ ℂ) f)
    (fun j => i (.inl j))).trans (nodeMass_scale _ L hl _ le_rfl)
  have eq : eval (fun j => gridNode ℂ (i (.inl j))) (MvPolynomial.map (algebraMap ℚ ℂ) f) =
      aeval z f := by
    rw [MvPolynomial.eval_map]
    rfl
  rw [eq] at hf
  rw [gridTensor_eq]
  refine (norm_sub_le _ _).trans (add_le_add hs ?_)
  rw [norm_smul,norm_div]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hf (norm_nonneg _)) (norm_nonneg _)

#print axioms gridTensorBound
end Q484.Signed.Direct
