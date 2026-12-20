import Q484.HeightFull.ChosenTorusUnit
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull MvPowerSeries
noncomputable section
variable {I J F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    [CompleteSpace K] [IsUltrametricDist K]
    (x : ChosenGenerator I J → F) (σ : F →+* K) (n : ℕ) (g₂ : F)
    (z : MarkParam I J → K) (row col : J → I) (S : PowerSeries F)
    (y : I → Fin 3 → K) (e : Fin d ≃ Col I J) (j : J)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1600000

theorem chosenTorusPair (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hρ : x (.inr (.inr (j,true))) * x (.inr (.inr (j,false))) = 1)
    (hs : UnitBound ((p:ℝ)^3) (PowerSeries.map σ S))
    (hq : ‖z (.inl (.inl (col j,0)))‖ ≤ ((p:ℝ)^6)⁻¹)
    (ha : ‖constantCoeff (chosenPhysicalCenterLog x σ n z row col e j +
      chosenPhysicalH σ g₂ z (chosenPhysicalMoving σ n g₂ y e (row j)) (col j))‖ ≤ ((p:ℝ)^2)⁻¹) :
    chosenTorusEnd x σ n g₂ z row col S y e j true *
      chosenTorusEnd x σ n g₂ z row col S y e j false = 1 := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hp0 := zero_lt_one.trans hp1
  have hrm : (p:ℝ)*((p:ℝ)^2)⁻¹ < 1 := by
    rw [← div_eq_mul_inv,div_lt_one (by positivity),pow_two]
    exact lt_mul_self hp1
  have hf (i : ℕ) : ‖((i.factorial : K)⁻¹)‖ ≤ (p:ℝ)^i := by
    rw [norm_inv]
    simpa only [one_div,inv_pow,inv_inv] using
      (one_div_le_one_div_of_le (by positivity) (hJet_factorial p K i))
  have he := chosenTotalExpValue_add _ _ (by positivity) ha
    (show ‖constantCoeff (- (chosenPhysicalCenterLog x σ n z row col e j +
      chosenPhysicalH σ g₂ z (chosenPhysicalMoving σ n g₂ y e (row j)) (col j)))‖ ≤ ((p:ℝ)^2)⁻¹
     by rw [map_neg,norm_neg]; exact ha) hp0.le hrm hf
  rw [add_neg_cancel] at he
  have hz : chosenTotalExpValue (0 : MvPowerSeries (Fin d) K) = 1 := by
    apply MvPowerSeries.ext
    intro k
    change (∑' i : ℕ, ((i.factorial:K)⁻¹)*coeff k ((0 : MvPowerSeries (Fin d) K)^i)) = _
    rw [tsum_eq_single 0 (fun i hi => by simp [zero_pow hi])]
    simp
  have hc : PowerSeries.constantCoeff S ≠ 0 := by
    intro h
    have h' := hs.1
    rw [← PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff,h,map_zero] at h'
    exact zero_ne_one h'
  have hi : PowerSeries.map σ S⁻¹ = (PowerSeries.map σ S)⁻¹ := by
    have h₁ : PowerSeries.map σ S * PowerSeries.map σ S⁻¹ = 1 := by
      rw [← map_mul,PowerSeries.mul_inv_cancel _ hc,map_one]
    exact left_inv_eq_right_inv (by rw [mul_comm]; exact h₁)
      (PowerSeries.mul_inv_cancel _ (hs.1.trans_ne one_ne_zero))
  have hu := (hs.mono (one_le_pow₀ hp1.le) (pow_le_pow_right₀ hp1.le (by decide : 3 ≤ 5))).hValue_inv (p := (p:ℝ)) (by exact_mod_cast hp.out.two_le) hq
  simp only [chosenTorusEnd,if_true,Bool.false_eq_true,if_false,hi]
  rw [mul_mul_mul_comm,← he,hz,mul_one,mul_mul_mul_comm,← map_mul,← map_mul,← map_mul C,hρ,hu]
  simp
#print axioms chosenTorusPair
end
end Q484.Signed.Direct


