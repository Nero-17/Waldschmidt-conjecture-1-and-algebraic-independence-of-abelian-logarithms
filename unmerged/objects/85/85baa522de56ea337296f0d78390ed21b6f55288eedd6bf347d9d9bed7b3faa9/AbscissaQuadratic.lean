import Mathlib

namespace Q484.HeightFull

variable {G : Type*} [AddCommGroup G] (H : G → ℝ)

theorem abscissaScale
    (parallelogram : ∀ x y, H (x+y) + H (x-y) = 2*H x + 2*H y)
    (n : ℕ) (x : G) : H (n • x) = (n : ℝ)^2 * H x := by
  have hz := parallelogram 0 0
  simp only [zero_add, sub_zero] at hz
  have hzero : H 0 = 0 := by linarith
  induction n using Nat.twoStepInduction with
  | zero => simp [hzero]
  | one => simp
  | more n ih ih' =>
    have hp := parallelogram ((n+1) • x) x
    rw [← succ_nsmul, show (n+1) • x - x = n • x by rw [succ_nsmul, add_sub_cancel_right],
      ih, ih'] at hp
    push_cast at hp ⊢
    linarith only [hp]

theorem abscissaNonneg
    (scale : ∀ (n : ℕ) x, H (n • x) = (n : ℝ)^2 * H x)
    {B : ℝ} (lower : ∀ x, B ≤ H x) (x : G) : 0 ≤ H x := by
  by_contra! hx
  obtain ⟨n, hn⟩ := exists_nat_gt (B / H x)
  have hs : (n : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  have h := (div_lt_iff_of_neg hx).mp (hn.trans_le hs)
  rw [← scale] at h
  exact (lower _).not_gt h

#print axioms abscissaScale
#print axioms abscissaNonneg
end Q484.HeightFull
