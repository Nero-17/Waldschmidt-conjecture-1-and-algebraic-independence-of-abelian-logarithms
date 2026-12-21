import JKTreeBranch

namespace Q484.Curve

theorem quotient_two_or_half {A Y : Type*} [AddCommGroup A] [AddCommGroup Y]
    (q : A →+ Y) (div : ∀ a : A, ∃ b : A, (2 : ℕ) • b = a) :
    (∃ y : Y, y ≠ 0 ∧ (2 : ℕ) • y = 0) ∨
    ∃ r : A →+ Y, ∀ a, (2 : ℕ) • r a = q a := by
  classical
  by_cases h : ∃ y : Y, y ≠ 0 ∧ (2 : ℕ) • y = 0
  · exact Or.inl h
  have inj : Function.Injective (fun y : Y => (2 : ℕ) • y) := by
    intro y z he
    apply sub_eq_zero.mp
    by_contra hn
    exact h ⟨y - z, hn, by rw [smul_sub, show (2 : ℕ) • y = (2 : ℕ) • z from he, sub_self]⟩
  choose a ha using div
  have lift (x : A) : (2 : ℕ) • q (a x) = q x := by rw [← map_nsmul, ha]
  refine Or.inr ⟨{ toFun := fun x => q (a x)
                   map_zero' := ?_
                   map_add' := ?_ }, lift⟩
  · apply inj
    change (2 : ℕ) • q (a 0) = (2 : ℕ) • (0 : Y)
    rw [lift, map_zero, smul_zero]
  · intro x y
    apply inj
    change (2 : ℕ) • q (a (x + y)) = (2 : ℕ) • (q (a x) + q (a y))
    rw [lift, smul_add, lift, lift, map_add]

end Q484.Curve
