import Q484.Quant.DivisionCost
import Q484.Scales.Simultaneous
namespace Q484.SingleCrystal
open Q484.Quant Q484.Scales Filter Asymptotics Module

theorem streamUnifiedField (k b : ℕ) (C : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∀ᶠ m : ℕ in atTop,
      ∀ (F : Type) [Field F] [NumberField F],
      (finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ C * ((m ^ k : ℕ):ℝ)^b →
      let fieldCost := ((2 * (k*b+1) : ℕ):ℝ) * Real.logb 2 (m:ℝ)
      0 < m ∧ C ≤ (m:ℝ) ∧
      (finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ C * ((m ^ k : ℕ):ℝ)^b ∧
      fieldCost ≤ (m:ℝ) * smoothR m ^ r ∧
      Real.logb 2 (finrank ℚ F:ℝ) + Real.logb 2 |(NumberField.discr F:ℝ)| /
        (finrank ℚ F:ℝ) ≤ fieldCost := by
  let A := ((2 * (k*b+1) : ℕ):ℝ)
  have hA : 0 < A := by unfold A; positivity
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_ge_atTop C),
    smooth_top.eventually (eventually_ge_atTop 1),
    ht.eventually ((isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).def
      (div_pos h₂ hA))] with m hm hC hR hl
  intro F _ _ price fieldCost
  refine ⟨hm,hC,price,?_,division_binary_cost F hm hC price⟩
  change ‖Real.log (m:ℝ)‖ ≤ Real.log 2 / A * ‖(m:ℝ) ^ (1:ℝ)‖ at hl
  rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hm)), abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m)] at hl
  have hu := hl
  refine le_trans ?_ (le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) m) (Real.one_le_rpow hR hr))
  change A * (Real.log (m:ℝ) / Real.log 2) ≤ (m:ℝ)
  calc
    _ ≤ A * ((Real.log 2 / A * (m:ℝ)) / Real.log 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu h₂.le) hA.le
    _ = _ := by field_simp

#print axioms streamUnifiedField
end Q484.SingleCrystal


