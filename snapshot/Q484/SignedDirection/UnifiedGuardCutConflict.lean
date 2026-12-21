import Q484.Scales.Paper

namespace Q484.JointCrystal
open Q484.Scales Filter

theorem unifiedGuardCutConflict {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {α : ℝ} (ha : 0 < α) (r : ℝ) :
    ∀ᶠ i in atTop, ∀ (t degree factor : ℕ) (mass base : ℝ),
      (t:ℝ) ≤ (seq i:ℝ)*smoothR (seq i)^r →
      precision α (seq i) (deg i) ≤ (degree:ℝ) →
      1 ≤ factor → 1 ≤ mass → 2 ≤ base →
      ¬ mass * base^(factor*degree) ≤ (2:ℝ)^t := by
  filter_upwards [scale.m_top.eventually (eventually_gt_atTop 0),
    (scale.R_D r (show 0 < 2*α by positivity)).bound
      (show (0:ℝ) < 1/2 by norm_num)] with i hm h
  intro t degree factor mass base ht hd hf hm₁ hb hop
  have hR := Real.rpow_pos_of_pos (smoothR_pos (seq i)) r
  simp only [Real.norm_of_nonneg hR.le,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (deg i)) _)] at h
  have hlt : smoothR (seq i)^r < (deg i:ℝ)^(2*α) := by linarith
  have htd : (t:ℝ) < (degree:ℝ) :=
    ht.trans_lt ((mul_lt_mul_of_pos_left hlt (Nat.cast_pos.mpr hm)).trans_le hd)
  have htd' : t < factor * degree :=
    (show t < degree by exact_mod_cast htd).trans_le (Nat.le_mul_of_pos_left degree hf)
  apply not_lt_of_ge hop
  calc
    (2:ℝ)^t < 2^(factor*degree) := pow_lt_pow_right₀ (by norm_num) htd'
    _ ≤ base^(factor*degree) := pow_le_pow_left₀ (by norm_num) hb _
    _ ≤ mass*base^(factor*degree) :=
      le_mul_of_one_le_left (pow_nonneg (by linarith) _) hm₁

#print axioms unifiedGuardCutConflict
end Q484.JointCrystal
