import Q484.JointCrystal.GridBounds

namespace Q484.CrystalFull
noncomputable section
open Q484.Crystal Q484.JointCrystal

variable {D : ℕ}

/-- Four independent coordinates on the box at lines 2972–2974. -/
def shiftWindow (a : Fin 2 × Fin 2 → Fin (D+1)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => (((a (i,j)).val + if i = j then 2 * (D+1) else 0 : ℕ) : ℂ)

theorem shiftWindow_entry (a : Fin 2 × Fin 2 → Fin (D+1)) (i j : Fin 2) :
    ‖shiftWindow a i j‖ ≤ 3 * ((D : ℝ) + 1) := by
  rw [shiftWindow,Matrix.of_apply,Complex.norm_natCast]
  exact_mod_cast (show (a (i,j)).val + (if i = j then 2 * (D+1) else 0) ≤ 3 * (D+1) by
    have h := (a (i,j)).isLt
    split <;> omega)

theorem shiftWindow_det (a : Fin 2 × Fin 2 → Fin (D+1)) :
    3 * ((D : ℝ) + 1)^2 ≤ ‖(shiftWindow a).det‖ := by
  have diag (i : Fin 2) : 2 * ((D : ℝ)+1) ≤ ‖shiftWindow a i i‖ := by
    rw [shiftWindow,Matrix.of_apply,if_pos rfl,Complex.norm_natCast]
    exact_mod_cast (Nat.le_add_left (2 * (D+1)) (a (i,i)).val)
  have off (i j : Fin 2) (h : i ≠ j) : ‖shiftWindow a i j‖ ≤ (D : ℝ)+1 := by
    rw [shiftWindow,Matrix.of_apply,if_neg h,add_zero,Complex.norm_natCast]
    exact_mod_cast (a (i,j)).isLt.le
  rw [Matrix.det_fin_two]
  refine le_trans ?_ (norm_sub_norm_le _ _)
  rw [norm_mul,norm_mul]
  have lo := mul_le_mul (diag 0) (diag 1) (by positivity) (norm_nonneg _)
  have hi := mul_le_mul (off 0 1 (by decide)) (off 1 0 (by decide))
    (norm_nonneg _) (by positivity)
  linarith

theorem shiftWindow_det_ne_zero (a : Fin 2 × Fin 2 → Fin (D+1)) :
    (shiftWindow a).det ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (shiftWindow_det a))

theorem shiftWindow_inv_entry (a : Fin 2 × Fin 2 → Fin (D+1)) (i j : Fin 2) :
    ‖(shiftWindow a)⁻¹ i j‖ ≤ 1 / ((D : ℝ)+1) := by
  have adj : ‖(shiftWindow a).adjugate i j‖ ≤ 3 * ((D : ℝ)+1) := by
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;>
      apply shiftWindow_entry
  rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,
    norm_mul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr (shiftWindow_det_ne_zero a))]
  refine adj.trans ?_
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  convert shiftWindow_det a using 1
  ring

/-- Supremum norm of the four scalar entries. -/
def windowNorm (B : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := ‖fun i j => B i j‖

theorem windowNorm_le {B : Matrix (Fin 2) (Fin 2) ℂ} {R : ℝ} (hr : 0 ≤ R)
    (h : ∀ i j, ‖B i j‖ ≤ R) : windowNorm B ≤ R :=
  (pi_norm_le_iff_of_nonneg hr).mpr fun i => (pi_norm_le_iff_of_nonneg hr).mpr (h i)

theorem shiftWindow_bounds (a : Fin 2 × Fin 2 → Fin (D+1)) :
    (shiftWindow a).det ≠ 0 ∧ windowNorm (shiftWindow a) ≤ 3 * ((D : ℝ)+1) ∧
      windowNorm (shiftWindow a)⁻¹ ≤ 1 / ((D : ℝ)+1) :=
  ⟨shiftWindow_det_ne_zero a,windowNorm_le (by positivity) (shiftWindow_entry a),
    windowNorm_le (by positivity) (shiftWindow_inv_entry a)⟩

/-- The determinant-one grid used by JointCrystal has five shear parameters. -/
theorem shearWindow_bounds {N : ℕ} (a : Fin 5 → Fin N) :
    let B := fiveShears (fun i => ((a i).val : ℂ))
    B.det = 1 ∧ windowNorm B ≤ (1 + (N : ℝ))^5 ∧ windowNorm B⁻¹ ≤ (1 + (N : ℝ))^5 :=
  ⟨fiveShears_det _,windowNorm_le (by positivity) (fun i j => (gridShearBounds a i j).1),
    windowNorm_le (by positivity) (fun i j => (gridShearBounds a i j).2)⟩

end
end Q484.CrystalFull
