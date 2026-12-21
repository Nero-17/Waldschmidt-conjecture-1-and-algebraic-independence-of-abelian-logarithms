import Mathlib

namespace Q484.ManyDeriv

variable {ι A : Type*} [DecidableEq ι]

/-- Apply the chosen factor derivative to a pure tensor representative. -/
def partialOn (D : ι → A → A) (i : ι) (x : ι → A) : ι → A :=
  fun k => if k = i then D k (x k) else x k

theorem iterate_apply (D : ι → A → A) (i : ι) (m : ℕ) (x : ι → A) (k : ι) :
    ((partialOn D i)^[m] x) k = if k = i then (D k)^[m] (x k) else x k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : k = i
    · subst k
      simp [partialOn, Function.iterate_succ_apply'] at ih ⊢
      exact congrArg (D i) ih
    · simp only [partialOn, if_neg h] at ih ⊢
      exact ih

theorem commute (D : ι → A → A) (i j : ι) :
    Function.Commute (partialOn D i) (partialOn D j) := by
  intro x
  funext k
  simp only [partialOn]
  split_ifs <;> rfl

theorem iterated (D : ι → A → A) (i j : ι) (m n : ℕ) :
    Function.Commute ((partialOn D i)^[m]) ((partialOn D j)^[n]) := by
  exact ((commute D i j).iterate_left m).iterate_right n

theorem monomial [Fintype ι] [CommMonoid A] (D : ι → A → A)
    (i j : ι) (m n : ℕ) (x : ι → A) :
    (∏ k, ((partialOn D i)^[m] ((partialOn D j)^[n] x)) k) =
    ∏ k, ((partialOn D j)^[n] ((partialOn D i)^[m] x)) k :=
  congrArg (fun y : ι → A => ∏ k, y k) (iterated D i j m n x)

end Q484.ManyDeriv
