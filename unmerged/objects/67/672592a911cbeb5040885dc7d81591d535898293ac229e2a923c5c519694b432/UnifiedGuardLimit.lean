import Q484.Scales.Absorption
import Q484.Scales.CriterionBudget
namespace Q484.SingleCrystal
open Q484.Scales Filter

theorem streamPrincipalLimitPriced {m D : ℕ → ℕ} (h : PaperScale m D)
    {k bound : ℕ} (hk : 0 < k) (hb : 2 ≤ bound) (p : ℕ) (c α : ℝ) :
    ∀ᶠ i in atTop, ∀ t : ℕ, (t:ℝ) ≤ precision α (m i) (D i)*smoothR (m i)^c →
      t*(2*p+15)+1 ≤ (m i)^bound ∧ t*(2*p+15) ≤ 2^(auxU k (m i)) := by
  filter_upwards [h.precision_square α (c+1),
    (smooth_top.comp h.m_top).eventually (eventually_gt_atTop ((2*p+15:ℕ):ℝ)),
    h.m_top.eventually (eventually_ge_atTop 1),
    h.m_top.eventually (grid_size hk 2), h.D_top.eventually (eventually_gt_atTop 0)] with i hs hr hm hu hd
  change 0 < D i at hd
  intro t ht
  have hR := smoothR_pos (m i)
  have hm' : (0:ℝ) < m i := by exact_mod_cast (show 0 < m i from hm)
  have hsq : precision α (m i) (D i)*smoothR (m i)^c*smoothR (m i) ≤ (m i:ℝ)^2 := by
    simpa only [precision,mul_zero,Real.rpow_zero,mul_one,Real.rpow_add hR,
      Real.rpow_one,mul_assoc] using hs
  have hlt : (t:ℝ)*((2*p+15:ℕ):ℝ) < (m i:ℝ)^2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))
      (lt_of_lt_of_le (mul_lt_mul_of_pos_left hr
        (mul_pos (show 0 < precision α (m i) (D i) by unfold precision; positivity) (Real.rpow_pos_of_pos hR c))) hsq)
  have hn : t*(2*p+15) < (m i)^2 := by exact_mod_cast hlt
  exact ⟨(Nat.succ_le_of_lt hn).trans (pow_le_pow_right₀ hm hb),hn.le.trans hu⟩

#print axioms streamPrincipalLimitPriced
end Q484.SingleCrystal


