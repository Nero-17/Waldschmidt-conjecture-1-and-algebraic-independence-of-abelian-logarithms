import Q484.MixedSlots.ThreeShiftLedgerTrimRankN7
import Q484.MixedFull.CorrectedFrequency

namespace Q484.MixedSlots
open Q484.Mixed Q484.Local Q484.Smooth Q484.Arch Q484.CompareFull Q484.Tensor
open scoped Classical

theorem threeShiftLedgerHLeftDiffN7 {X F : Type} [Fintype X] [DecidableEq X] [Field F]
    (σ : F →+* ℂ) (old new : Matrix X X F) (ideal : Matrix X X ℂ)
    {bad b : ℕ} {ε : ℝ}
    (loss : (new.map σ - old.map σ).rank ≤ b)
    (hleft : ∃ L E : Matrix X X ℂ, old.map σ = ideal + L + E ∧
      L.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε) :
    ∃ L E : Matrix X X ℂ, new.map σ = ideal + L + E ∧
      L.rank ≤ bad + b ∧ ∀ i j, ‖E i j‖ ≤ ε := by
  obtain ⟨L,E,eq,rank,small⟩ := hleft
  refine ⟨L + (new.map σ - old.map σ), E, ?_,
    (rankSumBound _ _).trans (Nat.add_le_add rank loss), small⟩
  rw [eq]
  abel

theorem threeShiftLedgerHLeftN7 {G F R W C : Type} [Fintype G] [DecidableEq G] [Field F]
    {d : ℕ} (J : ℕ) (σ : F →+* ℂ)
    (old new : R → W → G → (Fin d → ℕ) → F) (deleted : Finset G)
    (agree : ∀ r w y, y ∉ deleted → ∀ j, old r w y j = new r w y j)
    (valid : C → Prop)
    (ideal : C → R → W → Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ)
    {bad : ℕ} {ε : ℝ}
    (hleft : ∀ χ, valid χ → ∀ r w,
      ∃ L E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
        (productJet J (old r w)).map σ = ideal χ r w + L + E ∧
        L.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε) :
    ∀ χ, valid χ → ∀ r w,
      ∃ L E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
        (productJet J (new r w)).map σ = ideal χ r w + L + E ∧
        L.rank ≤ bad + deleted.card * Fintype.card (JetIndex d J) ∧
        ∀ i j, ‖E i j‖ ≤ ε := by
  intro χ hχ r w
  exact threeShiftLedgerHLeftDiffN7 σ _ _ _
    (threeShiftLedgerTrimRankN7 J σ (new r w) (old r w) deleted
      (fun y hy j => (agree r w y hy j).symm)) (hleft χ hχ r w)

#print axioms threeShiftLedgerHLeftDiffN7
#print axioms threeShiftLedgerHLeftN7
end Q484.MixedSlots
