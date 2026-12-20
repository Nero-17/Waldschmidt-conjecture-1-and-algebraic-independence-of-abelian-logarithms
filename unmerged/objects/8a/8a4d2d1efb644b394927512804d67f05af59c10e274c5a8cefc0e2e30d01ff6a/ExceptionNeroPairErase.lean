import Mathlib

namespace Q484.Crystal

variable {I K V : Type} [DecidableEq I]

def neroPairFill (i j : I) (a b : Fin 2)
    (p : {k : I // k ≠ i ∧ k ≠ j} → Fin 2) (k : I) : Fin 2 :=
  if hi : k = i then a else if hj : k = j then b else p ⟨k, hi, hj⟩

def neroPairDiff [Sub V] (x : (I → Fin 2) → V) (i j : I)
    (p : {k : I // k ≠ i ∧ k ≠ j} → Fin 2) : V :=
  x (neroPairFill i j 0 1 p) - x (neroPairFill i j 1 0 p)

theorem exceptionNeroPairSwap [Field K] [AddCommGroup V] [Module K V]
    (S : Submodule K V) (x : (I → Fin 2) → V)
    (h : ∀ i j, i ≠ j → ∀ p, neroPairDiff x i j p ∈ S)
    (p : I → Fin 2) (i j : I) : x (p ∘ Equiv.swap i j) - x p ∈ S := by
  by_cases hij : i = j
  · subst j
    simp
  let q : {k : I // k ≠ i ∧ k ≠ j} → Fin 2 := fun k => p k.val
  have orig : p = neroPairFill i j (p i) (p j) q := by
    funext k
    by_cases hi : k = i
    · subst k
      simp [neroPairFill]
    by_cases hj : k = j
    · subst k
      simp [neroPairFill, Ne.symm hij]
    simp [neroPairFill, hi, hj, q]
  have swap : p ∘ Equiv.swap i j = neroPairFill i j (p j) (p i) q := by
    funext k
    by_cases hi : k = i
    · subst k
      simp [neroPairFill]
    by_cases hj : k = j
    · subst k
      simp [neroPairFill, Ne.symm hij]
    simp [neroPairFill, hi, hj, q, Equiv.swap_apply_of_ne_of_ne hi hj]
  rw [swap, show x p = x (neroPairFill i j (p i) (p j) q) from congrArg x orig]
  have hd := h i j hij q
  unfold neroPairDiff at hd
  have cases₂ (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  rcases cases₂ (p i) with hi | hi <;> rcases cases₂ (p j) with hj | hj <;> rw [hi, hj]
  · simp
  · simpa only [neg_sub] using S.neg_mem hd
  · exact hd
  · simp

theorem exceptionNeroPairLess [Fintype I] (i j : I) :
    Fintype.card {k : I // k ≠ i ∧ k ≠ j} < Fintype.card I := by
  apply Fintype.card_lt_of_injective_not_surjective
    (fun k : {k : I // k ≠ i ∧ k ≠ j} => k.val) Subtype.val_injective
  intro h
  obtain ⟨k, hk⟩ := h i
  exact k.property.1 hk

#print axioms exceptionNeroPairSwap
#print axioms exceptionNeroPairLess
end Q484.Crystal

