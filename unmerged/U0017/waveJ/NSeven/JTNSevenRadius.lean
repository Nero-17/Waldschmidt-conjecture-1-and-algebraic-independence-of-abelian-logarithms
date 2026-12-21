import Mathlib

namespace Q484.AddGauss

variable {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]

def n7_recursive_multiple (F : E → E → E) (x : E) : ℕ → E
  | 0 => 0
  | n + 1 => F (n7_recursive_multiple F x n) x

theorem n7_multiple_error (F : E → E → E) (C r : ℝ) (hC : 0 ≤ C)
    (hF : ∀ u v, ‖u‖ ≤ r → ‖v‖ ≤ r →
      ‖F u v - (u + v)‖ ≤ C * (max ‖u‖ ‖v‖) ^ 2)
    (x : E) (hx : ‖x‖ ≤ r) (hs : C * ‖x‖ ≤ 1) (n : ℕ) :
    ‖n7_recursive_multiple F x n‖ ≤ ‖x‖ ∧
    ‖n7_recursive_multiple F x n - n • x‖ ≤ C * ‖x‖ ^ 2 := by
  induction n with
  | zero =>
    simp only [n7_recursive_multiple, zero_smul, sub_zero, norm_zero]
    exact ⟨norm_nonneg _, mul_nonneg hC (sq_nonneg _)⟩
  | succ n ih =>
    let y := n7_recursive_multiple F x n
    have hy : ‖y‖ ≤ ‖x‖ := ih.1
    have herr := hF y x (hy.trans hx) hx
    rw [max_eq_right hy] at herr
    have hsmall : C * ‖x‖ ^ 2 ≤ ‖x‖ := by
      rw [sq, ← mul_assoc]
      exact mul_le_of_le_one_left (norm_nonneg _) hs
    constructor
    · change ‖F y x‖ ≤ ‖x‖
      calc
        _ = ‖(F y x - (y + x)) + (y + x)‖ := by rw [sub_add_cancel]
        _ ≤ _ := (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le (herr.trans hsmall)
            ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy le_rfl)))
    · change ‖F y x - (n + 1) • x‖ ≤ _
      rw [succ_nsmul]
      have heq : F y x - (n • x + x) =
          (F y x - (y + x)) + (y - n • x) := by abel
      rw [heq]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le herr ih.2)

end Q484.AddGauss
