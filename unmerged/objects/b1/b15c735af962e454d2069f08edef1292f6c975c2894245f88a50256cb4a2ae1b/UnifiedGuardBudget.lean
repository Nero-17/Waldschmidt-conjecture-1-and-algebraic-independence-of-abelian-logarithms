import Q484.Scales.Paper
namespace Q484.SingleCrystal
open Q484.Scales Filter
set_option maxHeartbeats 2000000
theorem unifiedGuardSize (n dim wave rank M T bits₀ t U : ℕ) (op : ℝ)
    (hn : n+1 ≤ U) (ht : 3 ≤ t) (he : 2*U+2*M+T+1 ≤ t)
    (hw : (wave:ℝ) ≤ 2^t) (hr : (rank:ℝ) ≤ 2^t) (hd : (dim:ℝ) ≤ 2^t)
    (ho : 0 ≤ op) (hl : op ≤ 2^t) :
      (dim:ℝ)^(n+1) * (2^M + 2 / (2 : ℝ)^bits₀)^2 *
        ((wave:ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) * op) +
          (rank:ℝ) * (1 + 2 / (2 : ℝ)^bits₀) * (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits₀))^n + 1 ≤
          (2:ℝ)^((11:ℝ)*U*t) := by
  let B := (2:ℝ)^t
  have hB : (2:ℝ)^t ≤ B := le_rfl
  have hb : 2 ≤ B := (show (2:ℝ) ≤ 2^t by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ t by omega)).trans hB
  have hb1 : 1 ≤ B := by linarith
  have hb0 := zero_le_one.trans hb1
  have hnoise : 2 / (2:ℝ)^bits₀ ≤ 2 :=
    div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have hsum : B + 2 ≤ B^2 := by nlinarith
  have h1 : 1 + 2 / (2:ℝ)^bits₀ ≤ B^2 := by linarith only [hsum,hnoise,hb1]
  have h2 : (2:ℝ)^M + 2 / (2:ℝ)^bits₀ ≤ B^2 :=
    (add_le_add ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show M ≤ t by omega)).trans hB) hnoise).trans hsum
  have h3 : (2:ℝ)^(2*U+2*M+T+1) + 2 / (2:ℝ)^bits₀ ≤ B^2 :=
    (add_le_add ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he).trans hB) hnoise).trans hsum
  have h4 : op ≤ B^2 := hl.trans (by change B ≤ B^2; linarith only [hsum])
  have hd' := hd.trans hB
  have hw' := hw.trans hB
  have hr' := hr.trans hB
  have hbpow : 1 ≤ B^(n+1+2*2+6*n) := one_le_pow₀ hb1
  calc
    _ ≤ B^(n+1+2*2+6*n) + 1 := by
      refine add_le_add_left ?_ _
      calc
          _ ≤ B^(n+1) * (B^2)^2 * (B * (B^2 * B^2) + B * B^2 * B^2)^n := by gcongr
          _ ≤ B^(n+1) * (B^2)^2 * (B^6)^n := by
            have hs : B * (B^2 * B^2) + B * B^2 * B^2 ≤ B^6 := by
              convert mul_le_mul_of_nonneg_right hb (pow_nonneg hb0 5) using 1 <;> ring
            gcongr
          _ = B^(n+1+2*2+6*n) := by rw [pow_add B (n+1+2*2), pow_add B (n+1), pow_mul B 2, pow_mul B 6]
    _ ≤ B^(n+1+2*2+6*n+1) := by
      rw [pow_succ]
      nlinarith only [hbpow,mul_le_mul_of_nonneg_left hb (zero_le_one.trans hbpow)]
    _ ≤ _ := by
      unfold B
      rw [← pow_mul, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [Nat.cast_mul,mul_comm]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast (show n+1+2*2+6*n+1 ≤ 11*U by omega)
#print axioms unifiedGuardSize
end Q484.SingleCrystal
