import Q484.Scales.Absorption
import Q484.Scales.CriterionBudget

namespace Q484.JointCrystal
open Filter Q484.Scales

theorem manyDyadicScale {seq deg : ℕ → ℕ} (paper : PaperScale seq deg)
    {k bound : ℕ} (hk : 2 ≤ k) (hb : 2 ≤ bound) {α : ℝ} (hα : 0 < α) (β γ : ℝ) :
    ∀ᶠ a in atTop,
    let m := seq a
    let scale := precision α m (deg a) / 2
    1 ≤ ((2:ℝ)^(m^bound)) ∧
    (2:ℝ)^(scale * (smoothR m)^(β + γ + 2)) + 2 / (2:ℝ)^(2^(auxU k m):ℕ) ≤ (2:ℝ)^(m^bound) ∧
    (2:ℝ)^(scale * (smoothR m)^(β + γ + 2)) ≤ 2^(2^(auxU k m):ℕ) ∧
    40 ≤ (auxU k m:ℝ) ∧ (m:ℝ) ≤ scale := by
  have hk' : 0 < k := by omega
  filter_upwards [paper.precision_square α (β+γ+2),
    paper.threshold (show 0 < 2*α by positivity) 2,
    paper.m_top.eventually (grid_size hk' bound),
    (U_top hk' |>.comp paper.m_top).eventually (eventually_ge_atTop 40),
    paper.m_top.eventually (eventually_ge_atTop 2)] with a hs hd hg hu hm
  intro m scale
  have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hcap : (m:ℝ)^2 ≤ ↑(m^bound) := by
    rw [Nat.cast_pow]
    exact pow_le_pow_right₀ (by linarith) hb
  have hp : 1 ≤ m^bound := one_le_pow₀ (by omega)
  have hpow : (2:ℝ)^(scale * smoothR m^(β+γ+2)) ≤ 2^(m^bound-1) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [Nat.cast_sub hp, Nat.cast_one]
    change precision α m (deg a) * smoothR m^(β+γ+2) ≤ (m:ℝ)^2 at hs
    unfold scale
    nlinarith only [hs,hcap,hm',sq_nonneg ((m:ℝ)-2)]
  refine ⟨one_le_pow₀ (by norm_num),?_,
    hpow.trans (pow_le_pow_right₀ (by norm_num) ((Nat.sub_le _ _).trans hg)),?_,?_⟩
  · have hr : 2 / (2:ℝ)^(2^(auxU k m):ℕ) ≤ 1 := by
      rw [div_le_iff₀ (by positivity),one_mul]
      exact le_self_pow₀ (by norm_num) (by positivity)
    have he : (2:ℝ)^(m^bound) = 2^(m^bound-1)*(2:ℝ) := by
      rw [← pow_succ,Nat.sub_add_cancel hp]
    rw [he]
    linarith only [hr,hpow,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := m^bound-1)]
  · change 40 ≤ auxU k m at hu
    exact_mod_cast hu
  · change (m:ℝ) ≤ (m:ℝ)*(deg a:ℝ)^(2*α)/2
    linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) m)]

theorem manyDyadicMinor {seq deg : ℕ → ℕ} (paper : PaperScale seq deg)
    (L : Type) [Field L] [NumberField L] {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ a in atTop, smoothR (seq a)^(-γ) * (Module.finrank ℚ L : ℝ) < 2 := by
  filter_upwards [((tendsto_rpow_atTop hγ).comp (smooth_top.comp paper.m_top)).eventually
    (eventually_gt_atTop (Module.finrank ℚ L : ℝ))] with a ha
  change (Module.finrank ℚ L : ℝ) < smoothR (seq a)^γ at ha
  rw [Real.rpow_neg (smoothR_pos _).le, inv_mul_lt_iff₀ (Real.rpow_pos_of_pos (smoothR_pos _) _)]
  linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ L)]

#print axioms manyDyadicScale
#print axioms manyDyadicMinor
end Q484.JointCrystal
