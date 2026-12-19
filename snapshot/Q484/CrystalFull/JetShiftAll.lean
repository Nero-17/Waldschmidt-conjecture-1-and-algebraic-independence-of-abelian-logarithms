import Q484.CrystalFull.JetShiftSeries

namespace Q484.CrystalFull
variable {σ K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Fintype σ]

theorem jetShiftSeries_all (P : MvPowerSeries σ K) (a b : σ → K) {q r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (ha : ∀ i, ‖a i‖ ≤ r) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hP : ∀ d, ‖MvPowerSeries.coeff d P‖ ≤ q*((d.degree:ℝ)+1)) (n : ℕ) :
    HasSum (fun D : ℕ => jetShiftLayer P a b D n)
      (PowerSeries.coeff n (jetShiftSeries P a b)) := by
  have tail := (jetShiftSeries_bound P a b hr hr' ha hb hP n).1
  have zero : ∑ D ∈ Finset.range n, jetShiftLayer P a b D n = 0 := by
    apply Finset.sum_eq_zero
    intro D hD
    have h := jetShiftLayer_bound P a b hr ha hb hP D n
    rw [if_neg (not_le.mpr (Finset.mem_range.mp hD)),mul_zero] at h
    exact norm_le_zero_iff.mp h
  have h := (hasSum_nat_add_iff' n (f := fun D => jetShiftLayer P a b D n)
    (g := PowerSeries.coeff n (jetShiftSeries P a b)))
  rw [zero,sub_zero] at h
  apply h.mp
  simpa only [Nat.add_comm n] using tail

end Q484.CrystalFull
