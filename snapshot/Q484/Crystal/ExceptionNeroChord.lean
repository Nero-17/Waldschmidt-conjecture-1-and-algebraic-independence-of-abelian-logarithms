import Mathlib

open Filter

namespace Q484.Crystal

theorem nero_chord_cofinite {P G : Type*} [AddGroup P] [Mul G]
    (j : P → G)
    (h : ∀ x y : P, x ≠ 0 → y ≠ 0 → y ≠ x → y ≠ -x →
      j (x + y) = j x * j y) :
    ∀ x : P, x ≠ 0 → ∀ᶠ y in cofinite, j (x + y) = j x * j y := by
  intro x hx
  have avoid (a : P) : ∀ᶠ y in cofinite, y ≠ a := by
    rw [Filter.eventually_iff, Filter.mem_cofinite]
    exact (Set.finite_singleton a).subset fun y hy => by
      simpa using hy
  filter_upwards [avoid 0, avoid x, avoid (-x)] with y hy hxy hneg
  exact h x y hx hy hxy hneg

end Q484.Crystal
