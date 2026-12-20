import Q484.AddChange.GlobalIdeal
import Q484.PositiveSection.LetterRates
import Q484.Smooth.GlobalBlocks
import Q484.Smooth.GlobalShiftJointField
import Q484.Criterion.DiscYScale

namespace Q484.Main
open Q484.PositiveSection Q484.Smooth Q484.Scales Q484.Corners Q484.Compression
open NumberField Filter

theorem jet_corr_scale {m D : ℕ → ℕ} (h : PaperScale m D)
    (k : ℕ) {a : ℝ} (ha : 0 < a) (E b : ℝ) :
    ∀ᶠ i in atTop,
    let R := smoothR (m i)
    (Fintype.card (Fin k × Fin ⌈X (m i)^3⌉₊) : ℝ) *
      ((m i:ℝ)*R^E * Real.log 2) ≤ precision a (m i) (D i) * R^b := by
  filter_upwards [Q484.Criterion.discYScale h k,
    (h.R_D (1+E-b) (show 0 < 2*a by positivity)).bound zero_lt_one] with i hy hd
  intro R
  have hr : 0 < R := smoothR_pos _
  have hD : R^(1+E-b) ≤ (D i:ℝ)^(2*a) := by
    simpa only [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (smoothR_pos (m i)).le _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hd
  have hy' : (Fintype.card (Fin k × Fin ⌈X (m i)^3⌉₊) : ℝ) ≤ R :=
    (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans hy
  have hlog : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hab : R * R^E ≤ (D i:ℝ)^(2*a)*R^b := by
    rw [Real.rpow_sub hr, Real.rpow_add hr, Real.rpow_one] at hD
    exact (div_le_iff₀ (by positivity : 0 < R^b)).mp hD
  calc
    _ ≤ R * ((m i:ℝ)*R^E * 1) := by
      exact mul_le_mul hy' (mul_le_mul_of_nonneg_left hlog (by positivity))
        (by have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity) hr.le
    _ = (m i:ℝ) * (R * R^E) := by ring
    _ ≤ (m i:ℝ) * ((D i:ℝ)^(2*a)*R^b) := mul_le_mul_of_nonneg_left hab (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

end Q484.Main
#print axioms Q484.Main.jet_corr_scale
