import Mathlib.Topology.Maps.Basic

namespace Q484.Local

variable {X B Y : Type*} [TopologicalSpace X] [TopologicalSpace B]
    [TopologicalSpace Y]

-- Q484, lines 2823–2825. Every nonempty closed subset of a local
-- spectrum contains its closed point. The structure map is closed by finiteness.
theorem fwClosedMeetsSpecial {π : X → B} (hπ : IsClosedMap π)
    {s : B} (hs : ∀ C : Set B, IsClosed C → C.Nonempty → s ∈ C)
    {F : Set X} (hF : IsClosed F) (hne : F.Nonempty) :
    ∃ x ∈ F, π x = s := by
  exact hs (π '' F) (hπ F hF) (hne.image π)

theorem fwSpecialOperation {π : X → B} (hπ : IsClosedMap π)
    {s : B} (hs : ∀ C : Set B, IsClosed C → C.Nonempty → s ∈ C)
    {H : Set Y} (ho : IsOpen H) {op : X → Y} (hc : Continuous op)
    (hf : ∀ x, π x = s → op x ∈ H) : ∀ x, op x ∈ H := by
  intro x
  by_contra hx
  obtain ⟨z, hz, hzs⟩ := fwClosedMeetsSpecial hπ hs
    (ho.isClosed_compl.preimage hc) ⟨x, hx⟩
  exact hz (hf z hzs)

-- Use the structure maps of H and H ×_B H separately.
theorem fwSpecialInverseAddition {P : Type*} [TopologicalSpace P]
    {π : X → B} {ρ : P → B} (hπ : IsClosedMap π) (hρ : IsClosedMap ρ)
    {s : B} (hs : ∀ C : Set B, IsClosed C → C.Nonempty → s ∈ C)
    {H : Set Y} (ho : IsOpen H) {inv : X → Y} {add : P → Y}
    (hi : Continuous inv) (ha : Continuous add)
    (hif : ∀ x, π x = s → inv x ∈ H)
    (haf : ∀ p, ρ p = s → add p ∈ H) :
    (∀ x, inv x ∈ H) ∧ (∀ p, add p ∈ H) :=
  ⟨fwSpecialOperation hπ hs ho hi hif, fwSpecialOperation hρ hs ho ha haf⟩

end Q484.Local
