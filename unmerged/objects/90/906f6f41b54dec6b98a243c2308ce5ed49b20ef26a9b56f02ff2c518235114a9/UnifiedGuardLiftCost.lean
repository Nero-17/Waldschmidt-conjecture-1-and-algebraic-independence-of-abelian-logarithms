import Q484.Scales.Absorption
namespace Q484.JointCrystal
open Q484.Scales Filter

theorem unifiedGuardLiftCost (q : ℕ) [hp : Fact q.Prime] (M : ℝ) (hm : 0 ≤ M) :
    2 * (⌈M / (Real.log q / Real.log 2)⌉₊:ℝ) * Real.log q ≤
      2*M*Real.log 2 + 2*Real.log q := by
  have hq := Real.log_pos (show (1:ℝ) < q by exact_mod_cast hp.out.one_lt)
  have h₂ := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  rw [div_div_eq_mul_div]
  have h := Nat.ceil_lt_add_one (show 0 ≤ M * Real.log 2 / Real.log q by positivity)
  have h' := mul_lt_mul_of_pos_right h hq
  rw [add_mul,div_mul_cancel₀ _ hq.ne'] at h'
  linarith

theorem unifiedGuardLiftBudget {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    (q : ℕ) [Fact q.Prime] {u r : ℝ} (hu : 0 ≤ u) (hr : u+1 ≤ r) :
    ∀ᶠ i in atTop,
      let M := (seq i:ℝ)*smoothR (seq i)^u
      ∀ extra : ℝ, extra ≤ M * Real.log 2 →
      extra + 2 * (⌈M / (Real.log q / Real.log 2)⌉₊:ℝ) * Real.log q ≤
        ((seq i:ℝ)*smoothR (seq i)^r)*Real.log 2 := by
  have h₂ := Real.log_pos (show (1:ℝ)<2 by norm_num)
  filter_upwards [(smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 4),
    (tendsto_natCast_atTop_atTop.comp scale.m_top).eventually
      (eventually_ge_atTop (2*Real.log q / Real.log 2))] with i hR hm
  simp only [Function.comp_apply] at hR hm
  intro M extra hex
  have hR₁ : 1 ≤ smoothR (seq i) := by linarith
  have hM : (seq i:ℝ) ≤ M := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hR₁ hu)
  have hM₀ := (Nat.cast_nonneg _).trans hM
  have hq := (div_le_iff₀ h₂).mp (hm.trans hM)
  have hmul : M*4 ≤ (seq i:ℝ)*smoothR (seq i)^r := by
    refine (mul_le_mul_of_nonneg_left hR hM₀).trans ?_
    unfold M
    rw [mul_assoc,← Real.rpow_add_one (by linarith : smoothR (seq i) ≠ 0)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR₁ hr) (by positivity)
  linarith only [hex,hq,unifiedGuardLiftCost q M hM₀,mul_le_mul_of_nonneg_right hmul h₂.le]

#print axioms unifiedGuardLiftBudget
end Q484.JointCrystal

