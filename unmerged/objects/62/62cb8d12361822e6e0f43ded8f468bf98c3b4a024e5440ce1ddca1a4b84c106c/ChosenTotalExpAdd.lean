import Q484.HeightFull.ChosenTotalExpValue
namespace Q484.HeightGrid
open MvPowerSeries
noncomputable section
variable {d : ℕ} {K : Type} [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    (a b : MvPowerSeries (Fin d) K)
set_option maxHeartbeats 1600000
def chosenExpSeries (a : MvPowerSeries (Fin d) K) : PowerSeries (MvPowerSeries (Fin d) K) :=
  PowerSeries.mk fun i => C ((i.factorial:K)⁻¹) * a^i

theorem chosenExpSeries_add :
    chosenExpSeries (a+b) = chosenExpSeries a * chosenExpSeries b := by
  ext n : 1
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (chosenExpSeries a) * PowerSeries.coeff j (chosenExpSeries b))]
  simp only [chosenExpSeries,PowerSeries.coeff_mk,add_pow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have f : ((n.factorial:K)⁻¹) * (n.choose i:K) =
      ((i.factorial:K)⁻¹) * (((n-i).factorial:K)⁻¹) := by
    have he : (n.choose i:K) * (i.factorial:K) * ((n-i).factorial:K) = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
    have hn : (n.factorial:K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hi' : (i.factorial:K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hj : ((n-i).factorial:K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
    linear_combination he
  have he := congrArg (C (σ:=Fin d)) f
  rw [map_mul,map_mul,map_natCast] at he
  linear_combination (a^i*b^(n-i))*he

theorem chosenExpSeries_sums {M r : ℝ} (hm : 0 < M)
    (ha : ‖constantCoeff a‖ ≤ M) (hr : 0 ≤ r) (hrm : r*M < 1)
    (hf : ∀ i : ℕ, ‖((i.factorial : K)⁻¹)‖ ≤ r^i) :
    chosenTotalSums (chosenExpSeries a) (chosenTotalExpValue a) := by
  have h := chosenTotalSums.C a
  have h0 (j : ℕ) : ‖constantCoeff (PowerSeries.coeff j (PowerSeries.C a))‖ ≤ M := by
    rw [PowerSeries.coeff_C]
    split
    · exact ha
    · rw [map_zero,norm_zero]; exact hm.le
  intro k
  have hs := h.factorial hm h0 hr hrm hf k
  have hh : HasSum (fun i : ℕ => ((i.factorial : K)⁻¹) * coeff k (a^i)) _ :=
    hs.hasSum.prod_fiberwise (fun i => (h.pow i k).mul_left ((i.factorial : K)⁻¹))
  simp only [chosenExpSeries,PowerSeries.coeff_mk,coeff_C_mul]
  exact hh.summable.hasSum

theorem chosenTotalExpValue_add {M r : ℝ} (hm : 0 < M)
    (ha : ‖constantCoeff a‖ ≤ M) (hb : ‖constantCoeff b‖ ≤ M) (hr : 0 ≤ r) (hrm : r*M < 1)
    (hf : ∀ i : ℕ, ‖((i.factorial : K)⁻¹)‖ ≤ r^i) :
    chosenTotalExpValue (a+b) = chosenTotalExpValue a * chosenTotalExpValue b := by
  have h := (chosenExpSeries_sums a hm ha hr hrm hf).mul (chosenExpSeries_sums b hm hb hr hrm hf)
  rw [← chosenExpSeries_add] at h
  apply MvPowerSeries.ext
  intro k
  have ht := h k
  simp only [chosenExpSeries,PowerSeries.coeff_mk,coeff_C_mul] at ht
  exact ht.tsum_eq

#print axioms chosenTotalExpValue_add
end
end Q484.HeightGrid
