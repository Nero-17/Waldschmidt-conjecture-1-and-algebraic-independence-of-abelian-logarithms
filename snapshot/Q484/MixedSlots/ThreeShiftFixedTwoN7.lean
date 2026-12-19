import Q484.MixedSlots.ThreeShiftFixedDenN7

namespace Q484.MixedSlots

theorem threeShiftFixedTwoN7 {B V : Type} {A : B ⊕ Fin 2 → Type}
    [∀ i, AddCommGroup (A i)] {P : V → B ⊕ Fin 2 → Type}
    [∀ v i, AddCommGroup (P v i)]
    (moving : ∀ i : B, Finset (A (.inl i)))
    (embed : ∀ v i, A i →+ P v i) (base : ∀ v i, P v i)
    (v : V) (hit : ∀ i, P v i → Prop) :
    (∃ l : threeShiftPoleLabelsN7 (threeShiftFixedPolesN7 (A:=A) moving),
      hit l.1 (threeShiftPoleCenterN7 (threeShiftFixedPolesN7 (A:=A) moving) embed base v l)) ↔
    (∃ i : B, ∃ a ∈ moving i, hit (.inl i) (embed v (.inl i) a - base v (.inl i))) ∨
      hit (.inr 0) (-base v (.inr 0)) ∨ hit (.inr 1) (-base v (.inr 1)) := by
  constructor
  · rintro ⟨⟨i, a, ha⟩, h⟩
    cases i with
    | inl i => exact Or.inl ⟨i, a, ha, h⟩
    | inr i =>
      change a ∈ ({0} : Finset (A (.inr i))) at ha
      have hz := Finset.mem_singleton.mp ha
      subst a
      change hit (.inr i) (embed v (.inr i) 0 - base v (.inr i)) at h
      rw [map_zero, zero_sub] at h
      right
      fin_cases i
      · exact Or.inl h
      · exact Or.inr h
  · rintro (⟨i, a, ha, h⟩ | h | h)
    · exact ⟨⟨.inl i, a, ha⟩, h⟩
    · refine ⟨⟨.inr 0, 0, Finset.mem_singleton_self _⟩, ?_⟩
      change hit (.inr 0) (embed v (.inr 0) 0 - base v (.inr 0))
      rwa [map_zero, zero_sub]
    · refine ⟨⟨.inr 1, 0, Finset.mem_singleton_self _⟩, ?_⟩
      change hit (.inr 1) (embed v (.inr 1) 0 - base v (.inr 1))
      rwa [map_zero, zero_sub]

end Q484.MixedSlots
