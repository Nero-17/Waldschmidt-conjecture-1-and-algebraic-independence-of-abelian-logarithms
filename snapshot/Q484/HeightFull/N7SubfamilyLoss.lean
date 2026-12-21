import Q484.HeightFull.N6DeleteHallRows

namespace Q484.HeightFull
open Q484.Scales Finset
open scoped Classical

/-- Both counts are restricted to the very same family. The right sides
still use the size of the ambient grid. -/
theorem n7SubfamilyLoss
    {Y I : Type} [Fintype Y] [DecidableEq Y] [Fintype I]
    (m N : ℕ) (exc removed family : Finset Y)
    (extra : (exc \ removed).card * N^2 ≤ (Fintype.card I + 2) * Fintype.card Y)
    (total : exc.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card Y) :
    ((family ∩ exc) \ (family ∩ removed)).card * N^2 ≤
        (Fintype.card I + 2) * Fintype.card Y ∧
    (family ∩ exc).card * ⌊smoothR m⌋₊^40 ≤ Fintype.card Y ∧
    (Fintype.card Y < family.card * ⌊smoothR m⌋₊^40 →
      0 < ((family \ exc).card : ℝ)) ∧
    ((Fintype.card I + 2) * Fintype.card Y <
        (family \ removed).card * N^2 →
      0 < (((family \ removed) \ exc).card : ℝ)) := by
  have sub : (family ∩ exc) \ (family ∩ removed) ⊆ exc \ removed := by
    intro y hy
    obtain ⟨h, hn⟩ := mem_sdiff.mp hy
    obtain ⟨hf, he⟩ := mem_inter.mp h
    exact mem_sdiff.mpr ⟨he, fun hr => hn (mem_inter.mpr ⟨hf, hr⟩)⟩
  have hnew := (Nat.mul_le_mul_right (N^2) (card_le_card sub)).trans extra
  have hall := (Nat.mul_le_mul_right (⌊smoothR m⌋₊^40)
    (card_le_card (show family ∩ exc ⊆ exc from fun _ h => (mem_inter.mp h).2))).trans total
  refine ⟨hnew, hall, ?_, ?_⟩
  · intro size
    have h : ¬ family ⊆ exc := by
      intro incl
      exact (not_lt_of_ge ((Nat.mul_le_mul_right _ (card_le_card incl)).trans total)) size
    have pos : 0 < (family \ exc).card := by
      apply card_pos.mpr
      by_contra empty
      apply h
      intro y hy
      by_contra he
      exact empty ⟨y, mem_sdiff.mpr ⟨hy, he⟩⟩
    exact_mod_cast pos
  · intro size
    have h : ¬ family \ removed ⊆ exc := by
      intro incl
      have sub' : family \ removed ⊆ exc \ removed := by
        intro y hy
        exact mem_sdiff.mpr ⟨incl hy, (mem_sdiff.mp hy).2⟩
      exact (not_lt_of_ge ((Nat.mul_le_mul_right _ (card_le_card sub')).trans extra)) size
    have pos : 0 < ((family \ removed) \ exc).card := by
      apply card_pos.mpr
      by_contra empty
      apply h
      intro y hy
      by_contra he
      exact empty ⟨y, mem_sdiff.mpr ⟨hy, he⟩⟩
    exact_mod_cast pos

#print axioms n7SubfamilyLoss
end Q484.HeightFull
