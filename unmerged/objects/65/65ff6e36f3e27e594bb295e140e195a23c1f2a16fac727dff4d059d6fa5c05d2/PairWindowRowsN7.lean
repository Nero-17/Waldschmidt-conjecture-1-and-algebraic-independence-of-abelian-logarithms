import Q484.Smooth.JetLayers
import Q484.MovingCompare.RowSplit

namespace Q484.JointCrystal
open Q484.Smooth Q484.MovingCompare
open scoped Classical

theorem pairWindowRowsN7 {Γ G : Type} [Fintype G] (d J R : ℕ)
    (skipped : Finset G) (π : Γ → G ≃ G)
    (h : skipped.card * R ^ 8 ≤ Fintype.card G) :
    let bad := skipped.card
    let bad₀ := Fintype.card (JetIndex d J) * skipped.card
    bad * R ^ 8 ≤ Fintype.card G ∧
    bad₀ ≤ bad * (jetIndices d J).card ∧
    ∀ g : Γ, (skipped.map (π g).symm.toEmbedding).card = bad ∧
      Fintype.card (JetIndex d J) * (skipped.map (π g).symm.toEmbedding).card ≤ bad₀ ∧
      ∀ A : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
        (∀ i : JetIndex d J × G, i.2 ∉ skipped.map (π g).symm.toEmbedding →
          ∀ j, A i j = 0) → A.rank ≤ bad₀ := by
  intro bad bad₀
  refine ⟨h, ?_, ?_⟩
  · unfold bad₀ bad
    rw [jetIndices_card_eq, Nat.mul_comm]
  · intro g
    refine ⟨by simp [bad], ?_, ?_⟩
    · rw [Finset.card_map]
    · intro A hs
      let S := (Finset.univ : Finset (JetIndex d J)) ×ˢ skipped.map (π g).symm.toEmbedding
      have hc : S.card = bad₀ := by simp [S, bad₀]
      rw [← hc]
      apply rank_rows S
      intro i hi
      exact hs i (by simpa [S] using hi)

#print axioms pairWindowRowsN7
end Q484.JointCrystal

