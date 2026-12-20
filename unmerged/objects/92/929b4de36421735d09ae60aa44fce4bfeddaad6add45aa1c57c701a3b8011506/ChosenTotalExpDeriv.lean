import Q484.HeightFull.ChosenTotalExpAdd
namespace Q484.HeightGrid
open MvPowerSeries
noncomputable section
variable {d : ℕ} {K : Type} [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    (a : MvPowerSeries (Fin d) K)
set_option maxHeartbeats 900000

theorem chosenTotalExpDeriv (j : Fin d) {M r : ℝ} (hm : 0 < M)
    (ha : ‖constantCoeff a‖ ≤ M) (hr : 0 ≤ r) (hrm : r*M < 1)
    (hf : ∀ i : ℕ, ‖((i.factorial : K)⁻¹)‖ ≤ r^i) :
    pderiv j (chosenTotalExpValue a) = chosenTotalExpValue a * pderiv j a := by
  have hs := chosenExpSeries_sums a hm ha hr hrm hf
  have h (n : ℕ) : pderiv j (PowerSeries.coeff (n+1) (chosenExpSeries a)) =
      pderiv j a * PowerSeries.coeff n (chosenExpSeries a) := by
    simp only [chosenExpSeries,PowerSeries.coeff_mk,Derivation.leibniz,pderiv_C,
      Derivation.leibniz_pow,nsmul_eq_mul,smul_eq_mul,mul_zero,add_zero,Nat.add_sub_cancel]
    have he : C (((n+1).factorial:K)⁻¹) * ((↑(n+1):MvPowerSeries (Fin d) K)) = C ((n.factorial:K)⁻¹) := by
      rw [← map_natCast (C (σ:=Fin d) (R:=K)),← map_mul,Nat.factorial_succ,Nat.cast_mul]
      congr 1
      have hn : ((n+1:ℕ):K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      field_simp
    rw [← mul_assoc,he]
    ring
  rw [mul_comm (chosenTotalExpValue a)]
  apply MvPowerSeries.ext
  intro k
  have hd : HasSum (fun n : ℕ => coeff k (pderiv j (PowerSeries.coeff n (chosenExpSeries a))))
      (coeff k (pderiv j (chosenTotalExpValue a))) := by
    simp only [coeff_pderiv]
    exact (hs _).mul_right _
  rw [← hasSum_nat_add_iff' 1] at hd
  have h0 : pderiv j (PowerSeries.coeff 0 (chosenExpSeries a)) = 0 := by
    simp [chosenExpSeries]
  simp only [h,h0,Finset.range_one,Finset.sum_singleton,map_zero,sub_zero] at hd
  have hp := ((chosenTotalSums.C (pderiv j a)).mul hs) k
  simp only [PowerSeries.coeff_C_mul] at hp
  exact hd.unique hp
#print axioms chosenTotalExpDeriv
end
end Q484.HeightGrid
