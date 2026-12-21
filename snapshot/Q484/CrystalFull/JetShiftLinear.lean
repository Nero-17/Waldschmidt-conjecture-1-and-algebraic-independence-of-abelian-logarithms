import Q484.CrystalFull.JetShiftAll

namespace Q484.CrystalFull
variable {σ K : Type*} [NormedField K] [Fintype σ]

theorem jetShiftLayer_add (P Q : MvPowerSeries σ K) (a b : σ → K) (D n : ℕ) :
    jetShiftLayer (P + Q) a b D n = jetShiftLayer P a b D n + jetShiftLayer Q a b D n := by
  simp only [jetShiftLayer,map_add,add_mul,Finset.sum_add_distrib]

theorem jetShiftLayer_C_mul (c : K) (P : MvPowerSeries σ K) (a b : σ → K) (D n : ℕ) :
    jetShiftLayer (MvPowerSeries.C c * P) a b D n = c * jetShiftLayer P a b D n := by
  simp only [jetShiftLayer,MvPowerSeries.coeff_C_mul,mul_assoc,Finset.mul_sum]

theorem jetShiftSeries_add (P Q : MvPowerSeries σ K) (a b : σ → K)
    (hP : ∀ n, HasSum (fun D : ℕ => jetShiftLayer P a b D n)
      (PowerSeries.coeff n (jetShiftSeries P a b)))
    (hQ : ∀ n, HasSum (fun D : ℕ => jetShiftLayer Q a b D n)
      (PowerSeries.coeff n (jetShiftSeries Q a b))) :
    jetShiftSeries (P + Q) a b = jetShiftSeries P a b + jetShiftSeries Q a b := by
  ext n
  simp only [jetShiftSeries,map_add,PowerSeries.coeff_mk,jetShiftLayer_add]
  have hp := (summable_nat_add_iff n).mpr (hP n).summable
  have hq := (summable_nat_add_iff n).mpr (hQ n).summable
  simpa only [Nat.add_comm n] using hp.tsum_add hq

theorem jetShiftSeries_C_mul (c : K) (P : MvPowerSeries σ K) (a b : σ → K) :
    jetShiftSeries (MvPowerSeries.C c * P) a b = PowerSeries.C c * jetShiftSeries P a b := by
  ext n
  simp only [jetShiftSeries,PowerSeries.coeff_C_mul,PowerSeries.coeff_mk,
    jetShiftLayer_C_mul,tsum_mul_left]

theorem jetShiftSeries_add_hasSum (P Q : MvPowerSeries σ K) (a b : σ → K)
    (hP : ∀ n, HasSum (fun D : ℕ => jetShiftLayer P a b D n)
      (PowerSeries.coeff n (jetShiftSeries P a b)))
    (hQ : ∀ n, HasSum (fun D : ℕ => jetShiftLayer Q a b D n)
      (PowerSeries.coeff n (jetShiftSeries Q a b))) (n : ℕ) :
    HasSum (fun D : ℕ => jetShiftLayer (P+Q) a b D n)
      (PowerSeries.coeff n (jetShiftSeries (P+Q) a b)) := by
  simp only [jetShiftSeries_add P Q a b hP hQ,map_add,jetShiftLayer_add]
  exact (hP n).add (hQ n)

theorem jetShiftSeries_C_mul_hasSum (c : K) (P : MvPowerSeries σ K) (a b : σ → K)
    (hP : ∀ n, HasSum (fun D : ℕ => jetShiftLayer P a b D n)
      (PowerSeries.coeff n (jetShiftSeries P a b))) (n : ℕ) :
    HasSum (fun D : ℕ => jetShiftLayer (MvPowerSeries.C c * P) a b D n)
      (PowerSeries.coeff n (jetShiftSeries (MvPowerSeries.C c * P) a b)) := by
  simp only [jetShiftSeries_C_mul,PowerSeries.coeff_C_mul,jetShiftLayer_C_mul]
  exact (hP n).mul_left c

end Q484.CrystalFull
