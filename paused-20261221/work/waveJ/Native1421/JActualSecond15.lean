import JActual15
namespace Q484.Native1421
theorem doubledNormHeightTransfer {A H H' B E c x : ℝ}
    (hA : 0 ≤ A) (hH : 2 ≤ H) (hH' : 1 ≤ H')
    (hB : 1 ≤ B) (hE : 0 ≤ E) (hbound : H' ≤ H ^ B)
    (hc : 0 < c) (hc1 : c ≤ 1) (hx : 0 < x)
    (hactual : -Real.log (c * x) ≤ (2 : ℝ) ^ (A * Real.log (2 * H') ^ E)) :
    -Real.log x ≤ (2 : ℝ) ^ ((A * (B + 1) ^ E) * Real.log H ^ E) := by
  have hupper : 2 * H' ≤ H ^ (B + 1) := by
    rw [Real.rpow_add (by linarith : 0 < H), Real.rpow_one, mul_comm (H ^ B)]
    exact mul_le_mul hH hbound (by linarith) (by linarith)
  have hcx : c * x ≤ x := by simpa using mul_le_mul_of_nonneg_right hc1 hx.le
  exact (neg_le_neg (Real.log_le_log (mul_pos hc hx) hcx)).trans
    (hactual.trans (boundedHeightTransfer hA hH (by linarith : 2 ≤ 2 * H')
      (by linarith : 1 ≤ B + 1) hE hupper))
end Q484.Native1421
