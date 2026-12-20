import Q484.CrystalFull.ShiftWindow
import Q484.CrystalFull.ManyCharts

namespace Q484.CrystalFull
noncomputable section
variable {S : Type} {L : ℕ}

def shiftedFrame (a : Slots S → Fin L) (s : S) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => (((a (s,i,j)).val + if i = j then 2*L else 0 : ℕ) : ℂ)

theorem shiftedFrame_bounds (a : Slots S → Fin L) (s : S) :
    3*(L:ℝ)^2 ≤ (shiftedFrame a s).det.re ∧ (shiftedFrame a s).det ≠ 0 ∧
    (∀ i j, ‖shiftedFrame a s i j‖ ≤ 3*(L:ℝ)) ∧
    (∀ i j, ‖(shiftedFrame a s)⁻¹ i j‖ ≤ 3*(L:ℝ)) := by
  cases L with
  | zero => exact Fin.elim0 (a (s,0,0))
  | succ D =>
    let x := fun ij : Fin 2 × Fin 2 => a (s,ij)
    have h : shiftedFrame a s = shiftWindow x := rfl
    refine ⟨?_,?_,?_,?_⟩
    · have hi (i j : Fin 2) : ((a (s,i,j)).val:ℝ) ≤ (D:ℝ)+1 := by
        exact_mod_cast (a (s,i,j)).isLt.le
      have ho := mul_le_mul (hi 0 1) (hi 1 0) (by positivity) (by positivity)
      have hd := mul_le_mul (show 2*((D:ℝ)+1) ≤ ((a (s,0,0)).val:ℝ)+2*((D:ℝ)+1) by simp)
        (show 2*((D:ℝ)+1) ≤ ((a (s,1,1)).val:ℝ)+2*((D:ℝ)+1) by simp) (by positivity) (by positivity)
      simp [shiftedFrame, Matrix.det_fin_two,Complex.mul_re]
      linarith only [hd,ho]
    · rw [h]
      exact shiftWindow_det_ne_zero x
    · rw [h,Nat.cast_succ]
      exact shiftWindow_entry x
    · rw [h,Nat.cast_succ]
      intro i j
      refine (shiftWindow_inv_entry x i j).trans ?_
      exact (div_le_self zero_le_one (by simp : (1:ℝ) ≤ D+1)).trans (by linarith [Nat.cast_nonneg (α:=ℝ) D])

#print axioms shiftedFrame_bounds
end
end Q484.CrystalFull
