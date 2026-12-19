import Q484.Scales.CriterionBudget
import Q484.JointCrystal.CurveBoxGeometry
import Q484.JointCrystal.CurveBoxOnNumerics
namespace Q484.JointCrystal
open Filter Q484.Scales Q484.Smooth
theorem curveBoxMass {m D : ℕ → ℕ} (scale : PaperScale m D) (p : ℕ) :
    ∀ᶠ i in atTop, 1 ≤ smoothR (m i) ∧ (m i:ℝ)^p ≤ (2:ℝ)^⌈smoothR (m i)^2⌉₊ := by
  filter_upwards [(smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1),
    scale.m_top.eventually (grid_size (k := 1) (by decide) p),
    (scale.U_R 1 1 (show (0:ℝ)<1 by norm_num)).def zero_lt_one] with i hr hp hu
  have hu' : (auxU 1 (m i):ℝ) ≤ |smoothR (m i)| := by
    simpa only [Real.rpow_one,Real.norm_eq_abs,Nat.abs_cast,one_mul] using hu
  rw [abs_of_pos (smoothR_pos _)] at hu'
  change 1 ≤ smoothR (m i) at hr
  have ht : auxU 1 (m i) ≤ ⌈smoothR (m i)^2⌉₊ := by
    have hh := (hu'.trans (le_self_pow₀ hr (by decide : (2:ℕ) ≠ 0))).trans (Nat.le_ceil _)
    exact_mod_cast hh
  refine ⟨hr,le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ht)⟩
  exact_mod_cast hp
#print axioms curveBoxMass
end Q484.JointCrystal
