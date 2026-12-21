import Q484.CrystalFull.LiftSomePlace

namespace Q484.CrystalFull

/-- In the exceptional quadratic branch the same translate kills the
first differential and makes the dual differential a unit. -/
theorem n23_exceptional_translate {k : Type*} [Field k] [CharP k 2]
    (x y : k) (trace : x + y = 1) (degree : x * y = 0) :
    ∃ m : ℕ, m ≤ 1 ∧ x + (m : k) = 0 ∧ y + (m : k) = 1 := by
  rcases mul_eq_zero.mp degree with hx | hy
  · subst x
    rw [zero_add] at trace
    exact ⟨0, by decide, by simp, by simpa using trace⟩
  · subst y
    rw [add_zero] at trace
    have two : (1 : k) + 1 = 0 := by
      simpa only [Nat.cast_ofNat, one_add_one_eq_two] using
        (CharP.cast_eq_zero k 2)
    exact ⟨1, le_rfl, by simpa only [trace, Nat.cast_one] using two, by simp⟩

end Q484.CrystalFull
