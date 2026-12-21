import Mathlib

namespace Q484.JointCrystal
open Filter

noncomputable def manyPrecision (m : ℕ) : ℝ := 2 * (m : ℝ)^4 * Real.log 2

theorem manyPrecision_inv (m : ℕ) :
    ((2 : ℝ)^(2*m^4))⁻¹ = Real.exp (-manyPrecision m) := by
  have h : manyPrecision m = ((2*m^4 : ℕ) : ℝ) * Real.log 2 := by
    unfold manyPrecision
    push_cast
    rfl
  rw [h, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

theorem manyPrecision_le {m : ℕ} (hm : 4 ≤ m) :
    6 * (m : ℝ) + 3 + (m : ℝ)^4 ≤ manyPrecision m := by
  have h : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have h₃ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) h 3
  have h₄ := mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have hl : 2/3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  unfold manyPrecision
  linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ 2 * (m : ℝ)^4 by positivity)]

variable {α : Type*} {l : Filter α} {m : α → ℕ}

theorem manyPrecision_eventually (hm : Tendsto m l atTop) :
    ∀ᶠ r in l, 6 * (m r : ℝ) + 3 + (m r : ℝ)^4 ≤ manyPrecision (m r) :=
  (hm.eventually (eventually_ge_atTop 4)).mono fun _ h => manyPrecision_le h

theorem manyPrecision_tendsto (hm : Tendsto m l atTop) :
    Tendsto (fun r => manyPrecision (m r)) l atTop := by
  apply tendsto_atTop_mono' l _ (tendsto_natCast_atTop_atTop.comp hm :
    Tendsto (fun r => (m r : ℝ)) l atTop)
  filter_upwards [manyPrecision_eventually hm] with r hr
  change (m r : ℝ) ≤ manyPrecision (m r)
  linarith [Nat.cast_nonneg (α := ℝ) (m r), pow_nonneg (Nat.cast_nonneg (α := ℝ) (m r)) 4]

theorem manyPrecision_upper {f : α → ℝ} (hf : Tendsto f l atTop) (C : ℝ) :
    ∀ᶠ r in l, C ≤ Real.exp (f r) :=
  (Real.tendsto_exp_atTop.comp hf).eventually (eventually_ge_atTop C)

theorem manyPrecision_lower {f : α → ℝ} (hf : Tendsto f l atTop) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ r in l, Real.exp (-f r) ≤ c := by
  filter_upwards [hf.eventually (eventually_ge_atTop (-Real.log c))] with r hr
  exact (Real.exp_le_exp.mpr (by linarith : -f r ≤ Real.log c)).trans_eq (Real.exp_log hc)

end Q484.JointCrystal
