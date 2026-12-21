import Q484.CrystalFull.ShiftWindow
import Q484.JointCrystal.Comparison

namespace Q484.CrystalFull
open Q484.Crystal Q484.JointCrystal Matrix

theorem window_mulVec_bound {B : Matrix (Fin 2) (Fin 2) ℂ} {R : ℝ}
    (hr : 0 ≤ R) (h : ∀ i j, ‖B i j‖ ≤ R) (v : Fin 2 → ℂ) :
    ‖B *ᵥ v‖ ≤ 2 * R * ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have term (j : Fin 2) : ‖B i j * v j‖ ≤ R * ‖v‖ := by
    rw [norm_mul]
    exact mul_le_mul (h i j) (norm_le_pi_norm v j) (norm_nonneg _) hr
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  refine (norm_add_le _ _).trans ?_
  rw [mul_assoc,two_mul]
  exact add_le_add (term 0) (term 1)

theorem shiftWindow_mulVec {D : ℕ} (a : Fin 2 × Fin 2 → Fin (D+1)) (v : Fin 2 → ℂ) :
    ‖shiftWindow a *ᵥ v‖ ≤ 2 * (3 * ((D : ℝ)+1)) * ‖v‖ ∧
    ‖(shiftWindow a)⁻¹ *ᵥ v‖ ≤ 2 * (1 / ((D : ℝ)+1)) * ‖v‖ :=
  ⟨window_mulVec_bound (by positivity) (shiftWindow_entry a) v,
    window_mulVec_bound (by positivity) (shiftWindow_inv_entry a) v⟩

theorem shearNode_mulVec {ι κ : Type} {N : ℕ} (a : Node ι κ N) (v : Fin 2 → ℂ) :
    let B := fiveShears (shearAt a)
    ‖B *ᵥ v‖ ≤ 2 * (1 + (N : ℝ))^5 * ‖v‖ ∧
    ‖B⁻¹ *ᵥ v‖ ≤ 2 * (1 + (N : ℝ))^5 * ‖v‖ := by
  have h := gridShearBounds (fun i => a (.inr i))
  exact ⟨window_mulVec_bound (by positivity) (fun i j => (h i j).1) v,
    window_mulVec_bound (by positivity) (fun i j => (h i j).2) v⟩

end Q484.CrystalFull
