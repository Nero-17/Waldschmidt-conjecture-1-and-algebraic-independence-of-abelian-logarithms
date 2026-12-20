import Mathlib

namespace Q484.IntegralFirst
open Finset

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

private def flipAt (i : ι) : Equiv.Perm (ι → Bool) :=
  Function.Involutive.toPerm (fun s j => if j = i then !(s j) else s j)
    (by intro s; funext j; by_cases h : j = i <;> simp [h])

def signedEntry (V : κ → ι → ℝ) (p : Equiv.Perm ι) (s : ι → Bool)
    (r : κ) (i : ι) : ℝ := if s i then -V r (p i) else V r (p i)

theorem signed_row_cross (V : κ → ι → ℝ) (p : Equiv.Perm ι)
    (r : κ) (i j : ι) (h : i ≠ j) :
    ∑ s : ι → Bool, signedEntry V p s r i * signedEntry V p s r j = 0 := by
  have hh := Equiv.sum_comp (flipAt i)
    (fun s => signedEntry V p s r i * signedEntry V p s r j)
  have neg : ∀ s, signedEntry V p (flipAt i s) r i * signedEntry V p (flipAt i s) r j =
      -(signedEntry V p s r i * signedEntry V p s r j) := by
    intro s
    change signedEntry V p (fun k => if k = i then !(s k) else s k) r i *
      signedEntry V p (fun k => if k = i then !(s k) else s k) r j = _
    cases hs : s i <;> cases ht : s j <;> simp [signedEntry, h.symm, hs, ht]
  simp only [neg, sum_neg_distrib] at hh
  linarith

theorem permutation_row_average (f : ι → ℝ) (i : ι) :
    (Fintype.card ι : ℝ) * (∑ p : Equiv.Perm ι, f (p i)) =
      (Fintype.card (Equiv.Perm ι) : ℝ) * ∑ j, f j := by
  have same (j : ι) : (∑ p : Equiv.Perm ι, f (p j)) = ∑ p : Equiv.Perm ι, f (p i) := by
    simpa [Equiv.Perm.mul_apply] using
      (Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) (fun p : Equiv.Perm ι => f (p i)))
  calc
    _ = ∑ j : ι, ∑ p : Equiv.Perm ι, f (p j) := by
      simp_rw [same]
      simp
    _ = _ := by
      rw [sum_comm]
      have perm (p : Equiv.Perm ι) : (∑ j, f (p j)) = ∑ j, f j := Equiv.sum_comp p f
      simp [perm]

theorem signed_gram_row (V : κ → ι → ℝ) (r : κ) (i j : ι) :
    (Fintype.card ι : ℝ) * (∑ p : Equiv.Perm ι, ∑ s : ι → Bool,
      signedEntry V p s r i * signedEntry V p s r j) =
      if i = j then (Fintype.card (ι → Bool) : ℝ) *
        ((Fintype.card (Equiv.Perm ι) : ℝ) * ∑ k, V r k ^ 2) else 0 := by
  by_cases h : i = j
  · subst j
    have sq (p : Equiv.Perm ι) (s : ι → Bool) :
        signedEntry V p s r i * signedEntry V p s r i = V r (p i) ^ 2 := by
      cases hs : s i <;> simp [signedEntry, hs, pow_two]
    simp only [sq, ite_true, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    rw [mul_left_comm, permutation_row_average (fun k => V r k ^ 2) i]
  · simp [h, signed_row_cross V _ r i j h]

end Q484.IntegralFirst
