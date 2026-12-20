import Q484.Scales.Paper
namespace Q484.HeightGrid
open Q484.Scales Filter
theorem entry75JinLocalSlack {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    (k : ℕ) {α u r : ℝ} (ha : 0 < α) (hu : u+1 ≤ r) :
    ∀ᶠ i in atTop,
      let R := smoothR (seq i)
      let M := (seq i:ℝ)*R^u
      let P := precision α (seq i) (deg i)
      M*((k:ℝ)+1) ≤ (seq i:ℝ)*R^r ∧ M*k ≤ 40*(P-P/2) := by
  filter_upwards [(smooth_top.comp scale.m_top).eventually (eventually_ge_atTop ((k:ℝ)+1)),
    (scale.R_D r (show 0 < 2*α by positivity)).bound (by norm_num : (0:ℝ)<1)] with i hR hd
  intro R M P
  have hr : (k:ℝ)+1 ≤ R := hR
  have hr₁ : 1 ≤ R := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hp := zero_lt_one.trans_le hr₁
  have hh : M*((k:ℝ)+1) ≤ (seq i:ℝ)*R^r := by
    unfold M
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hr (by positivity)).trans ?_) (by positivity)
    rw [← Real.rpow_add_one hp.ne']
    exact Real.rpow_le_rpow_of_exponent_le hr₁ hu
  have hd' : R^r ≤ (deg i:ℝ)^(2*α) := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (smoothR_pos (seq i)).le _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (deg i)) _),one_mul] using hd
  have hh' : M*((k:ℝ)+1) ≤ P := hh.trans (mul_le_mul_of_nonneg_left hd' (by positivity))
  have hm : 0 ≤ M := by unfold M; positivity
  have hP : 0 ≤ P := by unfold P precision; positivity
  exact ⟨hh,by linarith⟩
#print axioms entry75JinLocalSlack
end Q484.HeightGrid
