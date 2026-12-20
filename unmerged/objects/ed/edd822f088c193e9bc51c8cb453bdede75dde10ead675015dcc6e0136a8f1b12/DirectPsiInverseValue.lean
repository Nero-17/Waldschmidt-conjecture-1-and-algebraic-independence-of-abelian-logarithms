import Q484.SignedFull.DirectPsiInverseNorm
import Q484.SignedFull.DirectPsiInverseEquation

namespace Q484.Signed.Direct
open MvPolynomial Q484.HeightGrid
variable {V R K : Type} [CommRing R] [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 1000000

theorem psiInverse_value (i : V) (Z : PowerSeries (MvPolynomial V R))
    (σ : MvPolynomial V R →+* K) {M D r : ℝ} (hm : 0 ≤ M) (hd : 0 ≤ D) (hr : 0 ≤ r)
    (hr' : r < 1) (hc : ‖σ (X i)‖ ≤ D*r) (hM : D*M ≤ 1)
    (hz : ∀ h, ‖σ (PowerSeries.coeff h Z)‖ ≤ M*r^h)
    (hc0 : σ (X i) ≠ 0) {z : K} (hs : HasSum (fun n => σ (PowerSeries.coeff n Z)) z) :
    HasSum (fun n => σ (PowerSeries.coeff n (psiInverse i Z))) (z - (σ (X i))⁻¹)⁻¹ := by
  let P := psiInverse i Z
  let f := fun n => σ (PowerSeries.coeff n P)
  let g := fun n => σ (PowerSeries.coeff n Z)
  let c := σ (X i)
  have hf : Summable (fun n => ‖f n‖) := Summable.of_nonneg_of_le (fun n => norm_nonneg _)
    (psiInverse_coeff_norm i Z σ hm hd hr hc hM hz)
    ((summable_geometric_of_lt_one hr hr').mul_left D)
  have hg : Summable (fun n => ‖g n‖) := Summable.of_nonneg_of_le (fun n => norm_nonneg _)
    hz ((summable_geometric_of_lt_one hr hr').mul_left M)
  have e : (∑' n, f n) * z =
      ∑' n, σ (PowerSeries.coeff n (P*Z)) := by
    rw [← hs.tsum_eq]
    exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg).trans
      (tsum_congr fun n => by simp only [PowerSeries.coeff_mul,map_sum,map_mul,f,g])
  have recn (n : ℕ) : σ (PowerSeries.coeff n (P*Z)) =
      c⁻¹ * f (n+1) + if n = 0 then 1 else 0 := by
    have h := psiInverse_equation i Z
    dsimp only at h
    rw [mul_sub,mul_one,mul_left_comm] at h
    have t := congrArg (fun s => σ (PowerSeries.coeff (n+1) s)) h
    simp only [map_sub,mul_assoc,PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_X,map_mul,apply_ite σ,map_one,map_zero,Nat.succ_inj] at t
    change _ = (σ (X i))⁻¹ * σ (PowerSeries.coeff (n+1) (psiInverse i Z)) + _
    apply (mul_right_inj' hc0).mp
    rw [mul_add,mul_inv_cancel_left₀ hc0]
    unfold P
    linear_combination t
  have h0 : f 0 = 0 := by simp [f,P,psiInverse]
  have hshift : (∑' n, f (n+1)) = ∑' n, f n := by
    simpa only [h0,zero_add] using (hf.of_norm.tsum_eq_zero_add).symm
  have hδ : HasSum (fun n : ℕ => if n = 0 then (1 : K) else 0) 1 := by
    simpa using (hasSum_single (f := fun n : ℕ => if n = 0 then (1 : K) else 0) 0 (fun n hn => if_neg hn))
  simp_rw [recn] at e
  rw [Summable.tsum_add ((summable_nat_add_iff 1).mpr hf.of_norm |>.mul_left c⁻¹)
    hδ.summable,tsum_mul_left,hshift,hδ.tsum_eq] at e
  have hprod : (∑' n, f n) * (z - c⁻¹) = 1 := by rw [mul_sub,e]; ring
  change HasSum f (z - c⁻¹)⁻¹
  rw [← eq_inv_of_mul_eq_one_left hprod]
  exact hf.of_norm.hasSum

#print axioms psiInverse_value
end Q484.Signed.Direct



