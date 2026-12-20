import Q484.MixedSlots.ThreeShiftBothHitN7
namespace Q484.MixedSlots
theorem threeShiftBothChosenN7 {V W L : Type} {N : ℕ}
    {E : V ⊕ W → L → Type} [∀ v l, AddCommGroup (E v l)]
    (a : ∀ v l, E v l)
    (finite : ∀ v : V, ∀ l, E (.inl v) l → Prop)
    (hf : ∀ v l y z, finite v l y → finite v l z → N • (y-z) = 0 → y = z)
    (q : ∀ w : W, ∀ l, ℂ →+ E (.inr w) l)
    (δ : ℝ)
    (sepArch : ∀ w l, ∀ a y z : E (.inr w) l,
      (∃ u : ℂ, q w l u = y-a ∧ ‖u‖ ≤ δ / (3 * N)) →
      (∃ u : ℂ, q w l u = z-a ∧ ‖u‖ ≤ δ / (3 * N)) →
      N • (y-z) = 0 → y = z) :
      ∃ hit : ∀ v l, E v l → Prop,
        (∀ v l y, hit (.inl v) l y ↔ finite v l y) ∧
        (∀ w l y, hit (.inr w) l y ↔ ∃ u : ℂ, q w l u = y - a (.inr w) l ∧
          ‖u‖ ≤ δ / (3 * N)) ∧
        ∀ v l y z, hit v l y → hit v l z → N • (y-z) = 0 → y = z := by
  let hit : ∀ v l, E v l → Prop
    | .inl v => finite v
    | .inr w => fun l y => ∃ u : ℂ, q w l u = y - a (.inr w) l ∧ ‖u‖ ≤ δ / (3 * N)
  refine ⟨hit,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,?_⟩
  intro v l y z hy hz h
  cases v with
  | inl v => exact hf v l y z hy hz h
  | inr w => exact sepArch w l (a (.inr w) l) y z hy hz h

#print axioms threeShiftBothChosenN7
end Q484.MixedSlots

