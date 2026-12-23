import Mathlib

namespace Q484.Projection
open Finset
open scoped InnerProductSpace

/- N6Kodaira 第 842–881 行，在 N6WeakHarmonicJet 给出闭截面候选后调用。
以实际候选 b 和内积估计替换 b、dom，另用候选属于弱核的证明将
span ℝ (Set.range b) 嵌入弱核，从而得到维数下界 m。 -/
theorem n6KernelGramIndependence {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {m : ℕ} (b : Fin m → U)
    (dom : ∀ i, (∑ j ∈ univ.erase i, |⟪b i, b j⟫_ℝ|) < ‖b i‖ ^ 2) :
    LinearIndependent ℝ b := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc k
  by_contra hk
  obtain ⟨i, hi, hmax⟩ := univ.exists_max_image (fun j => |c j|) ⟨k, mem_univ k⟩
  have pos : 0 < |c i| := (abs_pos.mpr hk).trans_le (hmax k (mem_univ k))
  have total : (∑ j, c j * ⟪b i, b j⟫_ℝ) = 0 := by
    simpa only [inner_sum, real_inner_smul_right, inner_zero_right] using
      congrArg (fun v : U => ⟪b i, v⟫_ℝ) hc
  rw [← sum_erase_add _ _ hi, real_inner_self_eq_norm_sq] at total
  have off : (∑ j ∈ univ.erase i, c j * ⟪b i, b j⟫_ℝ) = -(c i * ‖b i‖ ^ 2) :=
    eq_neg_of_add_eq_zero_left total
  have bound : |c i| * ‖b i‖ ^ 2 ≤ |c i| * ∑ j ∈ univ.erase i, |⟪b i, b j⟫_ℝ| := by
    calc
      _ = |∑ j ∈ univ.erase i, c j * ⟪b i, b j⟫_ℝ| := by
        have hs : |‖b i‖ ^ 2| = ‖b i‖ ^ 2 := abs_of_nonneg (sq_nonneg ‖b i‖)
        rw [off, abs_neg, abs_mul, hs]
      _ ≤ ∑ j ∈ univ.erase i, |c j * ⟪b i, b j⟫_ℝ| := abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hmax j (mem_univ j)) (abs_nonneg _)
  exact (not_lt_of_ge bound) (mul_lt_mul_of_pos_left (dom i) pos)

#print axioms n6KernelGramIndependence
end Q484.Projection
