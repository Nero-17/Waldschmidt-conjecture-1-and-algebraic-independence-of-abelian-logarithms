import Q484.Arch.Frequency

namespace Q484.MixedSlots
open Q484.Arch
open scoped Classical

theorem threeShiftFrequencyCount23 {α : Type} [Fintype α] [DecidableEq α]
    {d N ℓ R : ℕ} (ν : α → Fin d → ℕ) (hν : Function.Injective ν)
    (hl : 0 < ℓ) (hr : 0 < R) (hn : ℓ * R^40 ≤ N) :
    let edge := Finset.univ.filter fun x : α × (Fin d → Fin N) =>
      ∃ y : α × (Fin d → Fin N),
        (∃ u : Fin d → ℤ, (∀ i, |u i| ≤ ℓ) ∧ frequency ν y = frequency ν x + u) ∧
        frequencyBox ℓ R x ≠ frequencyBox ℓ R y
    edge.card * R^31 ≤ 2 * d * Fintype.card (α × (Fin d → Fin N)) := by
  intro edge
  have sub : edge ⊆ boxBad α d (axisBad N ℓ R) := by
    intro x hx
    obtain ⟨_, y, ⟨u, hu, he⟩, hne⟩ := Finset.mem_filter.mp hx
    by_contra h
    exact hne (frequency_local ν hν hl hr hn x y h u hu he).symm
  exact (Nat.mul_le_mul (Finset.card_le_card sub)
    (pow_le_pow_right₀ (show 1 ≤ R from hr) (show 31 ≤ (40 : ℕ) by decide))).trans
    (boxBad_card α d _ (axis_partition hl hr hn).1)

#print axioms threeShiftFrequencyCount23
end Q484.MixedSlots
