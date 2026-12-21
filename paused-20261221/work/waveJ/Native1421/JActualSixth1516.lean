import JActualFourth1516
import JActualSecond15
namespace Q484.Native1421
open Q484.Quant

theorem sixth15UniformClear {g t d d₀ r : ℕ} {A H H' B E c x : ℝ}
    (hgt : 0 < g ∨ 0 < t) (hd : 0 < d) (hle : d ≤ d₀) (hr : 2 ≤ r)
    (he : criticalExponent (2*g+t) (d₀*r) < E)
    (hA : 0 ≤ A) (hH : 2 ≤ H) (hH' : 1 ≤ H')
    (hB : 1 ≤ B) (hbound : H' ≤ H ^ B)
    (hc : 0 < c) (hc1 : c ≤ 1) (hx : 0 < x)
    (localEstimate : criticalExponent (2*g+t) (d*r) < E → 2 ≤ 2*H' →
      -Real.log (c * x) ≤ (2 : ℝ) ^ (A * Real.log (2 * H') ^ E)) :
    -Real.log x ≤ (2 : ℝ) ^ ((A * (B + 1) ^ E) * Real.log H ^ E) := by
  have he' := fourth16Threshold (n := 2*g+t) (by omega) hd hle hr he
  have hdr : 2 ≤ d*r := hr.trans (by simpa using Nat.mul_le_mul_right r (show 1 ≤ d by omega))
  have hpos := (fourth15MixedThreshold hgt hdr he').2
  exact doubledNormHeightTransfer hA hH hH' hB (by linarith) hbound hc hc1 hx
    (localEstimate he' (by linarith))
end Q484.Native1421

