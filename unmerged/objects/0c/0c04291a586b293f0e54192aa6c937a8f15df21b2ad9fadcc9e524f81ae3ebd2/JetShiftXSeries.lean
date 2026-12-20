import Q484.CrystalFull.JetShiftX
import Q484.CrystalFull.JetShiftSeries

namespace Q484.CrystalFull
open PowerSeries
variable {σ K : Type*} [NormedField K] [Fintype σ] [IsUltrametricDist K]

theorem jetShiftMon_high (a b : σ → K) (d : σ →₀ ℕ) (n : ℕ) (hn : d.degree < n) :
    coeff n (jetShiftMon a b d) = 0 := by
  classical
  induction d using Finsupp.induction generalizing n with
  | zero =>
    cases n <;> simp_all [jetShiftMon,coeff_one]
  | single_add i m d _ hne ih =>
    clear hne
    induction m generalizing n with
    | zero => simpa using ih n (by simpa using hn)
    | succ m hm =>
      rw [Finsupp.single_add,add_comm (Finsupp.single i m),add_assoc] at hn ⊢
      rw [map_add,Finsupp.degree_single] at hn
      have h : jetShiftMon a b (Finsupp.single i 1) = C (a i) + X*C (b i) := by
        simp [jetShiftMon]
      cases n with
      | zero => omega
      | succ k =>
        rw [jetShiftMon_add,h,add_mul,mul_assoc,map_add,coeff_C_mul,coeff_succ_X_mul,
          coeff_C_mul,hm (k+1) (by omega),hm k (by omega)]
        simp

theorem jetShiftSeries_of_hasSum (P : MvPowerSeries σ K) (a b : σ → K) (n : ℕ) (v : K)
    (hs : HasSum (fun D : ℕ => jetShiftLayer P a b D n) v) :
    coeff n (jetShiftSeries P a b) = v := by
  have hz : ∑ D ∈ Finset.range n, jetShiftLayer P a b D n = 0 := by
    apply Finset.sum_eq_zero
    intro D hD
    apply Finset.sum_eq_zero
    intro d hd
    rw [jetShiftMon_high a b d n ((mem_jetShiftDegrees.mp hd).trans_lt (Finset.mem_range.mp hD)),
      mul_zero]
  have ht := (hasSum_nat_add_iff' n).mpr hs
  rw [hz,sub_zero] at ht
  rw [jetShiftSeries,coeff_mk]
  simpa only [Nat.add_comm n] using ht.tsum_eq

variable (i : σ) (P : MvPowerSeries σ K) (a b : σ → K)
    (hP : ∀ n, HasSum (fun D : ℕ => jetShiftLayer P a b D n)
      (coeff n (jetShiftSeries P a b)))
include hP

theorem jetShiftSeries_X_mul_raw (n : ℕ) :
    HasSum (fun D : ℕ => jetShiftLayer (MvPowerSeries.X i * P) a b D n)
      (coeff n ((C (a i) + C (b i) * X) * jetShiftSeries P a b)) := by
  apply (hasSum_nat_add_iff' 1).mp
  rw [Finset.sum_range_one,jetShiftLayer_X_mul_degree_zero,sub_zero,
    mul_comm (C (b i)) X,add_mul,mul_assoc,map_add,coeff_C_mul]
  cases n with
  | zero =>
    simp only [jetShiftLayer_X_mul_zero,coeff_zero_eq_constantCoeff,map_mul,
      constantCoeff_X,zero_mul,add_zero]
    simpa only [coeff_zero_eq_constantCoeff] using (hP 0).mul_left (a i)
  | succ k =>
    simp only [jetShiftLayer_X_mul_succ,coeff_succ_X_mul,coeff_C_mul]
    exact ((hP (k+1)).mul_left (a i)).add ((hP k).mul_left (b i))

theorem jetShiftSeries_X_mul :
    jetShiftSeries (MvPowerSeries.X i * P) a b =
      (C (a i) + C (b i) * X) * jetShiftSeries P a b := by
  ext n
  exact jetShiftSeries_of_hasSum _ _ _ _ _ (jetShiftSeries_X_mul_raw i P a b hP n)

theorem jetShiftSeries_X_mul_hasSum (n : ℕ) :
    HasSum (fun D : ℕ => jetShiftLayer (MvPowerSeries.X i * P) a b D n)
      (coeff n (jetShiftSeries (MvPowerSeries.X i * P) a b)) := by
  rw [jetShiftSeries_X_mul i P a b hP]
  exact jetShiftSeries_X_mul_raw i P a b hP n

end Q484.CrystalFull
