import Mathlib

namespace Q484.MixedSlots

theorem firstPeriodPointKernel {D : Type*} [AddCommGroup D]
    (A B : D →+ D) (n : ℕ) (hcomp : ∀ x, B (A x) = n • x)
    (hs : Function.Surjective A)
    (hcard : Nat.card {x : D // n • x = 0} = n ^ 2)
    (heq : Nat.card A.ker = Nat.card B.ker) : Nat.card A.ker = n := by
  classical
  choose s hs' using hs
  let f : {x : D // n • x = 0} → B.ker × A.ker := fun x =>
    (⟨A x.val, (hcomp x.val).trans x.property⟩,
     ⟨x.val - s (A x.val), by
       change A (x.val - s (A x.val)) = 0
       rw [map_sub, hs', sub_self]⟩)
  let g : B.ker × A.ker → {x : D // n • x = 0} := fun y =>
    ⟨y.2.val + s y.1.val, by
      have h : A y.2.val = 0 := y.2.property
      rw [← hcomp, map_add, h, zero_add, hs']
      exact y.1.property⟩
  have hl : Function.LeftInverse g f := by
    intro x
    apply Subtype.ext
    exact sub_add_cancel _ _
  have hr : Function.RightInverse g f := by
    intro y
    have h : A y.2.val = 0 := y.2.property
    apply Prod.ext
    · apply Subtype.ext
      change A (y.2.val + s y.1.val) = y.1.val
      rw [map_add, h, zero_add, hs']
    · apply Subtype.ext
      change y.2.val + s y.1.val - s (A (y.2.val + s y.1.val)) = y.2.val
      rw [map_add, h, zero_add, hs', add_sub_cancel_right]
  have hc := Nat.card_congr (show {x : D // n • x = 0} ≃ B.ker × A.ker from
    ⟨f, g, hl, hr⟩)
  rw [hcard, Nat.card_prod, ← heq, ← pow_two] at hc
  exact (Nat.pow_left_injective (by decide : 2 ≠ 0)) hc.symm

#print axioms firstPeriodPointKernel
end Q484.MixedSlots
