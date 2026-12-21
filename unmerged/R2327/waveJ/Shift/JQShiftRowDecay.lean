import JLShiftDecay
import JPShiftDecayCast

namespace Q484.OneEquation

/-- Manuscript line 920. The polynomial test bound and the single-row
failure bound remain inputs. The same c is used in both estimates. -/
theorem jQShiftRowDecay (T L c M G : ℕ) (hg : 0 < G)
    {N A δ : ℝ} (hn : 3 ≤ N) (hc : A + 1 < δ * (c : ℝ))
    (ht : (T : ℝ) ≤ N ^ A)
    (hf : (L : ℝ) * ((M : ℝ) / G) ≤ N ^ (-δ)) :
    T * (L.choose c * M^c) * 3 < G^c := by
  apply jPShiftDecayBudget T L c M G hg
  have risk := jLShiftRiskUniform hn ht (by positivity : 0 ≤ (L : ℝ) * ((M : ℝ) / G)) hf c hc
  rw [mul_pow, ← mul_assoc] at risk
  exact risk

end Q484.OneEquation
