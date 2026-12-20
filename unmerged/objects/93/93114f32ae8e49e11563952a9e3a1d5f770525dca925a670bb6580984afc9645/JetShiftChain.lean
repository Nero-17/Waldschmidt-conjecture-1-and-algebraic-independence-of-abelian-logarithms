import Q484.CrystalFull.JetShiftSeries
import Q484.CrystalFull.JetShiftChainMon
import Q484.CrystalFull.JetShiftDerivBound

namespace Q484.CrystalFull
open PowerSeries
variable {σ K : Type*} [NormedField K] [Fintype σ] [IsUltrametricDist K]

theorem jetShiftLayer_chain (P : MvPowerSeries σ K) (a b : σ → K) (D n : ℕ) :
    jetShiftLayer P a b (D+1) (n+1) * ((n:K)+1) =
    ∑ i : σ, b i * jetShiftLayer (MvPowerSeries.pderiv i P) a b D n := by
  simp only [jetShiftLayer_pderiv,Finset.mul_sum]
  rw [Finset.sum_comm,jetShiftLayer,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  have h := congrArg (coeff n) (jetShiftMon_derivative a b d)
  rw [coeff_derivative,map_sum] at h
  simp only [coeff_C_mul] at h
  calc
    _ = MvPowerSeries.coeff d P *
        (coeff (n+1) (jetShiftMon a b d) * (↑(n+1:ℕ) : K)) := by push_cast; ring
    _ = _ := by
      rw [h,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intros
      ring

theorem jetShiftSeries_chain [IsUltrametricDist K] [CompleteSpace K]
    (P : MvPowerSeries σ K) (a b : σ → K) {q r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (ha : ∀ i, ‖a i‖ ≤ r) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hP : ∀ d, ‖MvPowerSeries.coeff d P‖ ≤ q*((d.degree:ℝ)+1)) :
    derivative (jetShiftSeries P a b) =
      ∑ i : σ, C (b i) * jetShiftSeries (MvPowerSeries.pderiv i P) a b := by
  ext n
  rw [coeff_derivative,map_sum]
  simp only [coeff_C_mul]
  have lhs := (jetShiftSeries_bound P a b hr hr' ha hb hP (n+1)).1.mul_right ((n:K)+1)
  have rhs := hasSum_sum (s:=Finset.univ) (fun i (_ : i ∈ (Finset.univ : Finset σ)) =>
    (jetShiftSeries_bound _ a b hr hr' ha hb (jetShift_pderiv_bound P i hP) n).1.mul_left (b i))
  have e := lhs.unique (rhs.congr_fun (by
    intro m
    rw [show n+1+m=n+m+1 by omega,jetShiftLayer_chain]))
  simpa only [Nat.cast_succ,mul_comm] using e

end Q484.CrystalFull
