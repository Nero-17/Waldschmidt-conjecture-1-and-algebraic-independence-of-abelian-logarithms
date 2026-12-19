import Q484.Scales.Paper
import Q484.Scales.CriterionBudget
namespace Q484.JointCrystal
open Q484.Scales Filter
set_option maxHeartbeats 3000000

theorem manyPairTaylorScale {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {α : ℝ} (ha : 0 < α) (s k : ℕ) {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ r in atTop,
    let R := smoothR (seq r)
    let P := precision α (seq r) (deg r)
    let T := P * R ^ (s:ℝ)
    let M := ⌈P * R ^ ((s+1:ℕ):ℝ)⌉₊
    1 ≤ T ∧ ∀ D H : ℕ, (D:ℝ) ≤ 2*T → (H:ℝ) ≤ 2*T →
      D + H*k ≤ M ∧
      2*T + ((H:ℝ) * Real.log ((H:ℝ)+2) + C * ((D:ℝ)+H)) ≤ M := by
  filter_upwards [scale.m_top.eventually (eventually_gt_atTop 1),
    scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (100+10*C+2*k)),
    scale.m_top.eventually (grid_size (k:=1) (by decide) 100),
    (scale.U_R 1 1 (a:=1) (by norm_num)).bound (by norm_num : (0:ℝ) < 1),
    (scale.precision_ratio α s).eventually (Iio_mem_nhds (by norm_num : (1:ℝ) < 2))]
    with r hm hd hr hg hu hl
  intro R P T M
  change 100+10*C+2*k ≤ R at hr
  have hr₁ : 1 ≤ R := by linarith
  have hr₀ : 0 < R := by linarith
  have hm₁ : (1:ℝ) < seq r := by exact_mod_cast hm
  have hd₁ : (1:ℝ) ≤ deg r := by exact_mod_cast hd
  have ht : 1 ≤ T := by
    unfold T P precision
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hm₁.le (Real.one_le_rpow hd₁ (by positivity)))
      (Real.one_le_rpow hr₁ (by positivity))
  have ht₀ : 0 < T := by linarith
  have hM : T * R ≤ M := by
    unfold M
    rw [Nat.cast_add,Nat.cast_one,Real.rpow_add hr₀,Real.rpow_one,← mul_assoc]
    exact Nat.le_ceil _
  have hu' : (auxU 1 (seq r):ℝ) ≤ R := by
    change ‖(auxU 1 (seq r):ℝ)^(1:ℝ)‖ ≤ 1 * ‖R^(1:ℝ)‖ at hu
    simpa [Real.norm_eq_abs,abs_of_pos hr₀] using hu
  have hlog : 100 * Real.log (seq r:ℝ) ≤ R := by
    have hpow : (seq r:ℝ)^100 ≤ (2:ℝ)^(auxU 1 (seq r)) := by exact_mod_cast hg
    have h := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow,Real.log_pow,Nat.cast_ofNat] at h
    exact h.trans ((mul_le_of_le_one_right (by positivity)
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])).trans hu')
  have hl' : Real.log T < 2 * Real.log (seq r:ℝ) :=
    (div_lt_iff₀ (Real.log_pos hm₁)).mp hl
  refine ⟨ht,?_⟩
  intro D H hD hH
  have hlogH : Real.log ((H:ℝ)+2) ≤ 3+R/50 := by
    have h := Real.log_le_log (by positivity : (0:ℝ)<H+2) (show (H:ℝ)+2 ≤ 4*T by linarith)
    rw [Real.log_mul (by norm_num) ht₀.ne'] at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  constructor
  · have h : (D:ℝ)+H*k ≤ (M:ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_right hH (Nat.cast_nonneg (α:=ℝ) k),
        mul_le_mul_of_nonneg_left hr ht₀.le, mul_nonneg hc ht₀.le]
    exact_mod_cast h
  · have h := mul_le_mul hH hlogH (Real.log_nonneg (by linarith)) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hD hH) hc,
      mul_le_mul_of_nonneg_left hr ht₀.le, mul_nonneg ht₀.le (Nat.cast_nonneg (α:=ℝ) k),
      mul_nonneg hc ht₀.le]
#print axioms manyPairTaylorScale
end Q484.JointCrystal
