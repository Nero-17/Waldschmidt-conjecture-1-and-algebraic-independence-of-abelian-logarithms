import Q484.JointCrystal.ManyNode
import Q484.Crystal.Pure

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull
open scoped Matrix.Norms.Operator

private theorem manyFrame_entry (A : Frame ℂ) (i j : Fin 2) : ‖A i j‖ ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  change ((‖A i j‖₊ : NNReal) : ℝ) ≤ _
  apply NNReal.coe_le_coe.mpr
  exact (Finset.single_le_sum (f := fun k => ‖A i k‖₊)
    (fun _ _ => zero_le _) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun r => ∑ k, ‖A r k‖₊) (Finset.mem_univ i))

theorem manyNodeMatrix_bound (F U : Frame ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ : Type} {D : ℕ} (y : ManyNode σ D) (s : σ) (i j : Fin 2),
      ‖(F * manyNodeMatrix ℂ y s * U⁻¹) i j‖ ≤ C * ((D : ℝ) + 1)^5 := by
  have hc : 0 ≤ shearConstant := by unfold shearConstant; positivity
  refine ⟨‖F‖ * shearConstant^5 * ‖U⁻¹‖ + 1, by positivity, ?_⟩
  intro σ D y s i j
  have h : ‖manyNodeMatrix ℂ y s‖ ≤ (shearConstant * (1 + (D : ℝ)))^5 := by
    apply fiveShears_norm
    intro t
    rw [Complex.norm_natCast]
    exact_mod_cast (show manyNodeNat y s t ≤ D from Nat.le_of_lt_succ (y s t).isLt)
  refine (manyFrame_entry _ i j).trans ((norm_mul_le _ _).trans ?_)
  refine (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg _))) (norm_nonneg _)).trans ?_
  rw [mul_pow, add_comm (1 : ℝ) (D : ℝ)]
  calc
    _ = ‖F‖ * shearConstant^5 * ‖U⁻¹‖ * ((D : ℝ) + 1)^5 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

end Q484.JointCrystal
