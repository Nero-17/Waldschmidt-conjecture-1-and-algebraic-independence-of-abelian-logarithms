import Q484.HeightDisk.Frame

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 900000

theorem frameExp_tsum (t q : K) :
    frameExp t q = ∑' n : ℕ, (-t*q)^n / (n.factorial : K) := by
  have hl : hJetKernel (fun _ => (0:K)) t = X * C (-t) := by
    ext n
    rw [hJetKernel,coeff_mk,coeff_mul_C,coeff_X]
    match n with
    | 0 => simp
    | 1 => simp
    | m+2 => simp
  unfold frameExp hValue
  apply tsum_congr
  intro n
  rw [hExpSeries_coeff (hJetKernel_zero _ t),hl,Finset.sum_eq_single n]
  · rw [mul_pow,← map_pow,coeff_mul_C,coeff_X_pow]
    simp
    <;> ring
  · intro k _ hk
    rw [mul_pow,← map_pow,coeff_mul_C,coeff_X_pow]
    simp [hk,Ne.symm hk]
  · simp

#print axioms frameExp_tsum
end Q484.HeightDisk
