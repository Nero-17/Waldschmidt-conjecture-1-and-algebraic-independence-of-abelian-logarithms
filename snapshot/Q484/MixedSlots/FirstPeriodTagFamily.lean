import Q484.MixedSlots.FirstPeriodMarkUnique

namespace Q484.MixedSlots

theorem firstPeriodTagFamily {I C : Type} [AddCommGroup C]
    (special : I ⊕ (I × Fin 4) → Type) [∀ i, AddCommGroup (special i)]
    (src : ∀ i, special (.inl i) ≃+ C)
    (q : ∀ l : I × Fin 4, special (.inl l.1) →+ special (.inr l))
    (β : I × Fin 4 → C →+ C)
    (h : ∀ l : I × Fin 4, ∃ b : special (.inr l) ≃+ C,
      ∀ x, b (q l x) = β l (src l.1 x)) :
    ∃ sb : ∀ i, special i ≃+ C, (∀ i, sb (.inl i) = src i) ∧
      ∀ (l : I × Fin 4) x, sb (.inr l) (q l x) = β l (sb (.inl l.1) x) := by
  refine ⟨(fun i => Sum.rec (motive := fun j => special j ≃+ C)
    src (fun l => Classical.choose (h l)) i), fun _ => rfl, ?_⟩
  exact fun l => Classical.choose_spec (h l)

#print axioms firstPeriodTagFamily
end Q484.MixedSlots
