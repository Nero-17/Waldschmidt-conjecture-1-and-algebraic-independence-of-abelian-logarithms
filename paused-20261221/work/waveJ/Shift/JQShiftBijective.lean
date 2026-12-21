import JPTorSample

namespace Q484.Local
open Finset

variable {draws k n : ℕ} {Grid : Type} [Fintype Grid]
  {Row : Fin draws → Type} [∀ j, Fintype (Row j)]

/-- Lines 918–922. Each position has its own marking equivalence, for
example fwVectorRow with a position-dependent base point. -/
theorem fwRowEventCard
    (v : ∀ j, Row j ≃ (Fin (n+1) → Grid))
    (event : (Fin draws → Fin (n+1) → Grid) → Prop) [DecidablePred event] :
    (univ.filter (fun x : ∀ j, Row j => event (fun j => v j (x j)))).card =
      (univ.filter event).card := by
  let e : (∀ j, Row j) ≃ (Fin draws → Fin (n+1) → Grid) :=
    Equiv.piCongrRight v
  apply Finset.card_bij (fun x _ => e x)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  · intro x _ y _ h
    exact e.injective h
  · intro y hy
    refine ⟨e.symm y, mem_filter.mpr ⟨mem_univ _, ?_⟩, e.apply_symm_apply y⟩
    change event (e (e.symm y))
    rw [e.apply_symm_apply]
    exact (mem_filter.mp hy).2

/-- Pull a product-grid estimate back along the actual sampled entries.
The test may couple the selected positions arbitrarily. -/
theorem fwRowSampleBound
    (v : ∀ j, Row j ≃ (Fin (n+1) → Grid))
    (e : Fin k ↪ Fin draws) (i : Fin (n+1))
    (test : (Fin k → Grid) → Prop) [DecidablePred test]
    (a b : ℕ)
    (h : b * (univ.filter (fun u : Fin draws → Fin (n+1) → Grid =>
      test ((fwMarkedSample (Equiv.refl _) e i u).1))).card ≤
      a * Fintype.card (Fin draws → Fin (n+1) → Grid)) :
    b * (univ.filter (fun x : ∀ j, Row j =>
      test (fun j => v (e j) (x (e j)) i))).card ≤
      a * Fintype.card (∀ j, Row j) := by
  have hc := fwRowEventCard v (fun u => test (fun j => u (e j) i))
  rw [hc, Fintype.card_congr (Equiv.piCongrRight v)]
  exact h

end Q484.Local
