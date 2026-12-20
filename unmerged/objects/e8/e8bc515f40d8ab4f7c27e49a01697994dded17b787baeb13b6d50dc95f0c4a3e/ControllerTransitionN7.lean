import Q484.Unnumbered.ControllerFiniteOutputN7
namespace Q484.Unnumbered.ControllerTransitionN7
open scoped Classical
noncomputable section
variable {State : Type} [Fintype State] [DecidableEq State] {J : Type}
def product (A : ℕ → Matrix State State ℝ) : ℕ → Matrix State State ℝ
  | 0 => 1
  | k+1 => product A k * A k

theorem oneStep (step : ℕ → State → State)
    (A : ℕ → Matrix State State ℝ) (k : ℕ)
    (unique : ∀ x y, A k x y = if y = step k x then 1 else 0)
    (read : Matrix State J ℝ) (x : State) (j : J) :
    (A k * read) x j = read (step k x) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (step k x)]
  · simp [unique]
  · intro y _ hy
    rw [unique, if_neg hy, zero_mul]
  · simp

theorem actualRead {n : ℕ} {Pair : Type} (c : ControllerRows n Pair)
    [Fintype c.State] [DecidableEq c.State] (u : Fin n → Bool) (q : Pair)
    (A : ℕ → Matrix c.State c.State ℝ)
    (unique : ∀ k < c.cap, ∀ x y, A k x y = if y = c.step q k x then 1 else 0)
    (k : ℕ) (hk : k ≤ c.cap) (read : Matrix c.State J ℝ) (j : J) :
    (product A k * read) (c.init u q) j = read (c.run u q k) j := by
  induction k generalizing read with
  | zero => rw [product, Matrix.one_mul, ControllerRows.run]
  | succ k ih =>
    rw [product, Matrix.mul_assoc, ih (by omega) (A k * read),
      ControllerRows.run, if_pos (show k < c.cap from hk)]
    exact oneStep (c.step q) A k (unique k hk) read (c.run u q k) j
end
#print axioms actualRead
end Q484.Unnumbered.ControllerTransitionN7
