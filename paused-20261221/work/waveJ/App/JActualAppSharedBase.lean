import Q484.Unnumbered20.SharedSaving

namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Real
open scoped Classical
set_option maxHeartbeats 1800000

theorem actualSharedBase29 {s d t : ℕ} {U : ℝ}
    (hs : 0 < s) (hd : 0 < d) (hu : 40 ≤ U) (hsu : (s : ℝ) ≤ U) :
    0 ≤ (∑ j : SharedEdge s t, (log (Fintype.card (edgeAlphabet d j)) / log 2) *
      Q484.Tensor.δ (chainPosition s U '' edgeSupport j)) -
        t * ((sqrt (1 + 4*((U^20)⁻¹)^2) - 1)/2)/2 := by
  have hu0 : 0 < U := by linarith
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s from hs)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hd)
  have hlog : 0 ≤ log d / log 2 :=
    div_nonneg (log_nonneg hd1) (log_nonneg (by norm_num))
  have hdim : (0 : ℝ) + 0 ≤ (s : ℝ) + log d / log 2 + (U^100)⁻¹ := by
    rw [zero_add]
    positivity
  refine le_trans ?_ (shared_station_saving (s := s) (d := d) (t := t)
    (U := U) (c := 0) (h := 0) hs (by linarith) hsu rfl hdim (by linarith))
  apply mul_nonneg (Nat.cast_nonneg t)
  apply Finset.sum_nonneg
  intro i _
  simp only [edgeExpense, mul_zero, zero_mul, add_zero, zero_add]
  unfold stationLength
  split <;> positivity

#print axioms actualSharedBase29
end Q484.Spectral
