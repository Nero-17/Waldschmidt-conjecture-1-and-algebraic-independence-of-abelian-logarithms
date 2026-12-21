import Mathlib

namespace Q484.Crystal
variable {M : Type*} [Monoid M]

/-- The factors occur in order C, σ C, ..., σ^(n-1) C. -/
def arrowTwistProduct36 (σ : M →* M) (C : M) : ℕ → M
  | 0 => 1
  | n + 1 => C * σ (arrowTwistProduct36 σ C n)

theorem transportArrowTwist36 (σ : M →* M) (C B F : M)
    (h : C * σ B = B * F) (n : ℕ) :
    arrowTwistProduct36 σ C n * (σ^[n]) B = B * arrowTwistProduct36 σ F n := by
  induction n with
  | zero => simp [arrowTwistProduct36]
  | succ n ih =>
    rw [arrowTwistProduct36, arrowTwistProduct36, Function.iterate_succ_apply',
      mul_assoc, ← map_mul, ih, map_mul, ← mul_assoc, h, mul_assoc]

theorem transportArrowTwistFixed36 (σ : M →* M) (C B F : M)
    (h : C * σ B = B * F) (n : ℕ) (fixed : (σ^[n]) B = B) :
    arrowTwistProduct36 σ C n * B = B * arrowTwistProduct36 σ F n := by
  simpa only [fixed] using transportArrowTwist36 σ C B F h n

#print axioms transportArrowTwist36
#print axioms transportArrowTwistFixed36
end Q484.Crystal
