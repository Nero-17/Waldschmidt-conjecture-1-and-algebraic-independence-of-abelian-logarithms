import Q484.MixedSlots.ThreeShiftFixedRowsN7

namespace Q484.MixedSlots
open scoped Classical

theorem threeShiftFixedArchN7 {G L : Type} [Fintype G] [DecidableEq G]
    {E : L → Type} [∀ l, AddCommGroup (E l)]
    (N : ℕ) (δ : L → ℝ) (q : ∀ l, ℂ →+ E l)
    (a : ∀ l, E l) (read : ∀ l, G → E l) (hit : ∀ l, E l → Prop)
    (ha : ∀ l y, hit l y ↔ ∃ u : ℂ, q l u = y - a l ∧ ‖u‖ ≤ δ l / (3*N))
    (g : G) (good : g ∉ Finset.univ.filter (fun y : G => ∃ l, hit l (read l y))) :
    ∀ l, (¬ ∃ u : ℂ, q l u = read l g - a l ∧ ‖u‖ ≤ δ l / (3*N)) ∧
      ∀ u : ℂ, q l u = read l g - a l → δ l / (3*N) < ‖u‖ := by
  intro l
  have miss : ¬ ∃ u : ℂ, q l u = read l g - a l ∧ ‖u‖ ≤ δ l / (3*N) :=
    fun h => good (Finset.mem_filter.mpr ⟨Finset.mem_univ g, l, (ha l _).mpr h⟩)
  exact ⟨miss, fun u hu => lt_of_not_ge fun h => miss ⟨u, hu, h⟩⟩

#print axioms threeShiftFixedArchN7
end Q484.MixedSlots
