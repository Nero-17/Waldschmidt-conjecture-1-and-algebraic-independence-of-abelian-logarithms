import Q484.ReceivingFull.BadRank

namespace Q484.Mixed

theorem deleted_rows {F L I : Type} [Field F] [NormedField L] [Fintype I] [DecidableEq I]
    (ι : F →+* L) (Z : Matrix I I F) (sample : Matrix I I L) (bad : Finset I)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ i ∉ bad, ∀ j, ‖ι (Z i j) - sample i j‖ ≤ ε) :
    ∃ original : Matrix I I L, (Z.map ι - original).rank ≤ bad.card ∧
      ∀ i j, ‖(original - sample) i j‖ ≤ ε := by
  let original : Matrix I I L := Matrix.of fun i j =>
    if i ∈ bad then sample i j else ι (Z i j)
  refine ⟨original, Q484.ReceivingFull.bad_rows ι Z original bad ?_, ?_⟩
  · intro i hi j
    simp [original, hi]
  · intro i j
    by_cases hi : i ∈ bad
    · simpa [original, hi] using hε
    · simpa [original, hi] using h i hi j

end Q484.Mixed
