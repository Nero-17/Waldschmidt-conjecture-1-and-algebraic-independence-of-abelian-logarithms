import Q484.QuantFull.PureSourcePhase

namespace Q484.QuantTheta
open Q484.CompareFull Q484.ChartPhysical Q484.Mixed Q484.Main
open scoped Classical

theorem towerFrequencySize {n l m : ℕ} {T : Type} [Fintype T] [DecidableEq T]
    (ιe : Fin l ≃ Letter (Fin n ⊕ T)) (freq : BoundedFrequency l m) :
    (∑ i, |(sourceTorusFreq ιe freq i : ℝ)|) ≤ (Fintype.card T : ℝ) * m ∧
    ∀ i, |(gridWeight ιe (sourceTorusFreq ιe freq) i : ℝ)| ≤ (m : ℝ) := by
  refine ⟨sourceTorusFreqBudget ιe freq, ?_⟩
  intro i
  unfold gridWeight
  by_cases h : ∃ r : T, ιe i = .inr (.inl (.inr r))
  · obtain ⟨r,hr⟩ := h
    rw [Finset.sum_eq_single r, if_pos hr, mul_one, sourceTorusFreq, Int.cast_neg, abs_neg]
    · have hi := freq.property (ιe.symm (.inr (.inl (.inr r))))
      have h' : |freq.val (ιe.symm (.inr (.inl (.inr r))))| ≤ (m:ℤ) := by
        rw [abs_le]
        constructor <;> omega
      exact_mod_cast h'
    · intro t _ ht
      simp [hr, Ne.symm ht]
    · simp
  · push Not at h
    simp [h]

end Q484.QuantTheta
