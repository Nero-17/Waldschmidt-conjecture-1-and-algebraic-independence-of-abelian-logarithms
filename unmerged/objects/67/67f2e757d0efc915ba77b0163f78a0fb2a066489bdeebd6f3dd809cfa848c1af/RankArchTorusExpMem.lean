import Q484.HeightFull.ChosenTwistSmall
import Q484.HeightFull.TwistExponential

namespace Q484.Height
open NormedSpace Q484.Mixed
open scoped NNReal ENNReal

theorem rankArchTorusExpMem (p : ℕ) [hp : Fact p.Prime] (gamma : ℚ_[p])
    (hg : ‖gamma‖ < (p:ℝ)^(-(1:ℝ)/((p:ℝ)-1))) :
    gamma ∈ Metric.eball (0 : ℚ_[p]) (expSeries ℚ_[p] ℚ_[p]).radius := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hs : ‖(p : ℚ_[p])‖ < 1 := by
    rw [Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ hp1
  have hr1 : (p:ℝ)^(-(1:ℝ)/((p:ℝ)-1)) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos hp1.le
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.mpr hp1.le)
  have hrp : ((p:ℝ)^(-(1:ℝ)/((p:ℝ)-1)))^(p-1) ≤ ‖(p : ℚ_[p])‖ := by
    have hne : (p:ℝ)-1 ≠ 0 := ne_of_gt (sub_pos.mpr hp1)
    rw [Padic.norm_p,← Real.rpow_mul_natCast (by positivity),Nat.cast_sub hp.out.one_lt.le,
      Nat.cast_one,div_mul_cancel₀ _ hne,Real.rpow_neg_one]
  rw [Metric.mem_eball, edist_zero_right]
  refine lt_of_lt_of_le ?_ (expSeries_radius_ge_of_pow hp.out hs
    (r := ⟨_,(norm_nonneg gamma).trans hg.le⟩) hr1 hrp)
  exact ENNReal.coe_lt_coe.mpr (show ‖gamma‖₊ < _ from hg)

theorem rankArchTorusTwist (p : ℕ) [hp : Fact p.Prime] (t q : ℚ_[p])
    (ht : ‖t‖ ≤ ((p:ℝ)^6)⁻¹) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) :
    ‖-(t*q)‖ ≤ twistRadius p := by
  rw [norm_neg]
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  exact Q484.HeightDisk.twistSmall_mul p t q ht
    (hq.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hp1)))

#print axioms rankArchTorusExpMem
#print axioms rankArchTorusTwist
end Q484.Height
