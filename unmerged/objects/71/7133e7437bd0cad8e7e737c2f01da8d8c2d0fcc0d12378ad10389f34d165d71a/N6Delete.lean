import Q484.HeightFull.Rank61DeleteSingle

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal
open scoped Classical
variable {I B : Type} [LinearOrder I] [Fintype I] [AddCommGroup B]
    {d N : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem n6Delete (e : Fin d ≃ SingleCol I (PairIndex I))
    (β : killedBy N B ≃+ ZMod N × ZMod N) (π : Equiv.Perm G)
    (family removed : Finset G) :
    ∃ keep : Finset G, keep ⊆ family ∧
      (family.card - keep.card) * N^2 ≤ removed.card * N^2 +
        (Fintype.card I + 2) * Fintype.card G ∧
      ∀ x ∈ keep, x ∉ removed ∧ ∀ i : I ⊕ (Fin 2 ⊕ Fin 2),
        chosenGeneratorBase β (((π x).toAdd ∘ e.symm) ∘ collapseCol) i ≠ 0 := by
  obtain ⟨chart,hc,hx⟩ := rank61DeleteSingle e β π
  refine ⟨family \ (removed ∪ chart), Finset.sdiff_subset, ?_, ?_⟩
  · have h : family.card ≤ (family \ (removed ∪ chart)).card + (removed ∪ chart).card := by
      refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
      intro x h
      by_cases hx' : x ∈ removed ∪ chart
      · exact Finset.mem_union_right _ hx'
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h,hx'⟩)
    have ht := Finset.card_union_le removed chart
    refine le_trans (Nat.mul_le_mul_right (N^2) (show family.card -
        (family \ (removed ∪ chart)).card ≤ removed.card + chart.card by omega)) ?_
    rw [Nat.add_mul]
    exact Nat.add_le_add_left hc _
  · intro x h
    have hn := (Finset.mem_sdiff.mp h).2
    exact ⟨fun a => hn (Finset.mem_union_left _ a), hx x (fun a => hn (Finset.mem_union_right _ a))⟩

#print axioms n6Delete
end Q484.HeightGrid
