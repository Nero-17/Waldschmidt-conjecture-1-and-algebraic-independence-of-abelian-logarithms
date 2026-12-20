import Q484.HeightFull.MarkedRightAt
import Q484.CompareFull.ReceiveLiftScale
namespace Q484.CompareFull
open Q484.Stopping Q484.Scales Q484.Smooth Q484.Compression Q484.Upper Q484.MovingCompare Q484.Local Filter
open scoped Classical NumberField
set_option maxHeartbeats 900000

theorem chosenMeasuredDen {m T c w : ℕ} {R M : ℝ} (hc : 0 < c) (hw : 0 < w)
    (hh : Real.log ((w*c^T*T.factorial : ℕ):ℝ) ≤ (m:ℝ)*R^25*Real.log 2)
    (hM : (m:ℝ)*R^25 ≤ M) :
    let small := Real.log ((w * T.factorial : ℕ):ℝ) / Real.log 2
    ((w*T.factorial : ℕ):ℝ) ≤ (2:ℝ)^M ∧
    Real.log ((w*T.factorial : ℕ):ℝ) ≤ small * Real.log 2 ∧
    small * Real.log 2 + T * Real.log (c:ℝ) ≤ (m:ℝ)*R^25*Real.log 2 := by
  intro small
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h0 : 0 < ((w*T.factorial : ℕ):ℝ) := by positivity
  have he : small * Real.log 2 = Real.log ((w*T.factorial : ℕ):ℝ) :=
    div_mul_cancel₀ _ hl.ne'
  have h : Real.log ((w*T.factorial : ℕ):ℝ) + T * Real.log (c:ℝ) ≤ (m:ℝ)*R^25*Real.log 2 := by
    rw [show w*c^T*T.factorial = w*T.factorial*c^T by ring,Nat.cast_mul,Nat.cast_pow,
      Real.log_mul h0.ne' (by positivity),Real.log_pow] at hh
    exact hh
  rw [he]
  refine ⟨?_,le_rfl,h⟩
  rw [← Real.log_le_log_iff h0 (by positivity : (0:ℝ)<2^M),Real.log_rpow (by norm_num : (0:ℝ)<2)]
  exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg (by exact_mod_cast hc : (1:ℝ) ≤ c)))).trans
      (h.trans (mul_le_mul_of_nonneg_right hM hl.le))
#print axioms chosenMeasuredDen
end Q484.CompareFull
