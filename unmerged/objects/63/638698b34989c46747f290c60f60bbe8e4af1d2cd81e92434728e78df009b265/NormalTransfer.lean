import Q484.Tensor.ProbeNormalSupport
import Q484.Spectral.PlacedInstance

namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Real

/-- Compare two normalizations of the very same placement. The local
model only has to pay for the tensor when its selector is positive. -/
theorem normal_placed_transfer {S T I : Type} [Fintype S] [Fintype T] [Fintype I]
    {cost : ProbeGlobalCost} {p : S → ℝ × ℝ} {r : T → ℝ × ℝ}
    {Q : OrdinarySystem S} {R : OrdinarySystem T} {a b w : ℝ}
    (full : ProbeNormal cost p Q a) (small : ProbeNormal cost r R b)
    (i : I → S) (j : I → T) (same : (fun k => p (i k)) = fun k => r (j k))
    (D : I → Type) [∀ k, Fintype (D k)] (V : (∀ k, D k) → ℂ)
    (ha : 0 < a) (hw : 0 ≤ w)
    (bound : 0 < b → R.placed j D V ≤ exp (w * log 2 / b)) :
    Q.placed i D V ≤ exp (w * log 2 / a) := by
  by_cases hV : V = 0
  · subst V
    rw [probePlacedZero]
    exact (exp_pos _).le
  have agree := full.placed i D V hV
  rw [same, small.placed j D V hV] at agree
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h : b * (log (R.placed j D V) / log 2) ≤ w := by
    rcases small.nonneg.eq_or_lt with hz | hb
    · rw [← hz, zero_mul]
      exact hw
    rcases (R.placedNonneg j D V).eq_or_lt with hz | hv
    · rw [← hz, log_zero, zero_div, mul_zero]
      exact hw
    rw [← mul_div_assoc, div_le_iff₀ h2, mul_comm b]
    apply (le_div_iff₀ hb).mp
    simpa only [log_exp] using log_le_log hv (bound hb)
  rw [agree, ← mul_div_assoc, div_le_iff₀ h2] at h
  rcases (Q.placedNonneg i D V).eq_or_lt with hz | hv
  · rw [← hz]
    exact (exp_pos _).le
  rw [← log_le_log_iff hv (exp_pos _), log_exp, le_div_iff₀ ha, mul_comm _ a]
  exact h

#print axioms normal_placed_transfer
end Q484.Unnumbered20
