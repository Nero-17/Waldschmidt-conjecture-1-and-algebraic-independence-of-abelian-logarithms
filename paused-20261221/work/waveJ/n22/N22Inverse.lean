import Mathlib

namespace Q484.N22Inverse
open Finset
variable {R : Type*} [NormedRing R]

theorem coeff_bound (ultra : ∀ x y : R, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (A : R) (B F : ℕ → R) (q n : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hA : ‖A‖ ≤ (q : ℝ)) (hB : ∀ i ≤ n / q, ‖B i‖ ≤ M)
    (hF : ∀ i, ‖F i‖ ≤ 1)
    (heq : B n = ∑ i ∈ range (n / q + 1), A * B i * F (n - q * i)) :
    ‖B n‖ ≤ (q : ℝ) * M := by
  rw [heq]
  generalize hs : range (n / q + 1) = s
  have hsub : s ⊆ range (n / q + 1) := by rw [hs]
  clear hs
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty, norm_zero]; positivity
  | @insert i s hi ih =>
    rw [sum_insert hi]
    refine (ultra _ _).trans (max_le ?_ (ih (fun j hj => hsub (mem_insert_of_mem hj))))
    have hi' : i ≤ n / q := Nat.le_of_lt_succ (mem_range.mp (hsub (mem_insert_self i s)))
    calc
      _ ≤ ‖A * B i‖ * ‖F (n - q*i)‖ := norm_mul_le _ _
      _ ≤ ((q : ℝ) * M) * 1 := mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul hA (hB i hi') (norm_nonneg _) (Nat.cast_nonneg _)))
        (hF _) (norm_nonneg _) (by positivity)
      _ = _ := mul_one _

end Q484.N22Inverse
