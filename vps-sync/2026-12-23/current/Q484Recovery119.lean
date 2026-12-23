import Q484Recovery120
import Q484.Spectral.SweepPatternBound
import Q484.Spectral.SweepAssembly
namespace Q484.Spectral
open Real Filter Topology
open scoped Classical

theorem n50_max119 (x ρ : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (h : x ≤ ρ) :
    patternEntropy x ≤ patternEntropy (min ρ (2/3)) := by
  by_cases hr : ρ ≤ 2/3
  · rw [min_eq_left hr]
    rcases (hx.1.trans h).eq_or_lt with hz | hp
    · rw [le_antisymm h (hz.symm.le.trans hx.1)]
    · simpa using sweepEntropyBound x ρ ρ hx hp hr h
  · rw [min_eq_right (le_of_not_ge hr)]
    have hs : sweepSlope (2/3) = 0 := by
      unfold sweepSlope
      rw [← Real.log_mul (by norm_num : (1:ℝ)-2/3 ≠ 0) (by norm_num : (2:ℝ) ≠ 0),
        show ((1:ℝ)-2/3)*2 = 2/3 by norm_num, sub_self, zero_div]
    simpa only [hs, mul_zero, add_zero] using
      sweepEntropyBound x (2/3) ρ hx (by norm_num) le_rfl h

theorem n50_recovery119 {r R : ℕ}
    (W : (Fin r → Fin R) → Finset (Fin (R^3) → Fin 3))
    (k : (Fin r → Fin R) → ℕ) (v : (Fin r → Fin R) → ℝ) (m l u T : ℝ)
    (hl : 0 ≤ l) (hu : 0 ≤ u) (ht : 0 ≤ T)
    (hne : ∀ j, (W j).Nonempty) (hk : ∀ j, k j ≤ Fintype.card (Fin (R^3)))
    (hw : ∀ j, ∀ w ∈ W j, correctionCount w = k j)
    (hv : ∀ j, v j ∈ Set.Icc (0:ℝ) 1)
    (hf : ∀ j, (k j : ℝ) = Fintype.card (Fin (R^3)) * v j)
    (hm : m ∈ Set.Icc (0:ℝ) 1)
    (hs : ∑ j, v j = Fintype.card (Fin r → Fin R) * m) (hr : m ≤ l+u) :
    (∀ j, ((W j).card : ℝ) ≤ (2 : ℝ)^((R^3 : ℕ) * patternEntropy (v j))) ∧
    log (∏ j, ((W j).card : ℝ)) / log 2 ≤
      (Fintype.card (Fin r → Fin R) : ℝ) * Fintype.card (Fin (R^3)) *
        patternEntropy (min (l+u) (2/3)) ∧
    Tendsto (fun n : ℕ => T * (log (Fintype.card (GridProfile r n l u)) / log 2) /
      (n : ℝ)^(r+2)) atTop (𝓝 0) := by
  refine ⟨?_,?_,(n50_recovery120 r l u T hl hu ht).2⟩
  · intro j
    simpa only [Fintype.card_fin, patternEntropy] using
      sweepPatterns (W j) (k j) (hk j) (hw j) (v j) (hv j).1 (hv j).2 (hf j)
  · exact (sweepTotalArrangementBits W k v m hne hk hw hv hf hm hs).trans
      (mul_le_mul_of_nonneg_left (n50_max119 m (l+u) hm hr) (by positivity))

theorem n50_limit119 (w M A L a b : ℝ) (hl : 0 ≤ L) (hn : 0 ≤ a+b) (hr : a+b ≤ 2/3)
    (sweep : ∀ l u : ℝ, a < l → b < u → l+u < 1 →
      ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → Nonempty (SweepEstimates w M A L l u C δ)) :
    w ≤ M + (a+b)*A + L*patternEntropy (min (a+b) (2/3)) := by
  rw [min_eq_left hr]
  exact planarOfSweep w M A L a b hl hn hr sweep

#print axioms n50_recovery119
#print axioms n50_limit119
end Q484.Spectral
