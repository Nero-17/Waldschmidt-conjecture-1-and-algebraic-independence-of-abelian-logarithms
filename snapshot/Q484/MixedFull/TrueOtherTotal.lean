import Q484.ReceivingFull.GridAux

namespace Q484.Mixed
open Q484.Scales Q484.ReceivingFull Filter
set_option maxHeartbeats 1800000

theorem trueOtherTotal {m D : ℕ → ℕ} (h : PaperScale m D)
    (k g : ℕ) (B : ℝ) :
    ∀ᶠ j in atTop, let R := smoothR (m j)
    let N := m j ^ k
    let Hf := R^(64*(g+5))
    0 ≤ Hf + Hf + Real.log N + Real.log (max 1 B) ∧
    Hf + Hf + Real.log N + Real.log (max 1 B) ≤ R^(64*(g+5)+1) := by
  filter_upwards [gridAux h k (z := 64) le_rfl,
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop (Real.log (max 1 B))),
    h.m_top.eventually (eventually_ge_atTop 1)] with j aux hb hm
  intro R N Hf
  obtain ⟨hr,hl,_,_⟩ := aux
  change 100 ≤ R at hr
  change Real.log (max 1 B) ≤ R at hb
  have hr₁ : 1 ≤ R := by linarith
  have hr₀ := zero_lt_one.trans_le hr₁
  have hn : 0 ≤ Real.log N := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ N from one_le_pow₀ hm))
  have hb₀ : 0 ≤ Real.log (max 1 B) := Real.log_nonneg (le_max_left _ _)
  have hp : 0 ≤ Hf := pow_nonneg hr₀.le _
  have h₁ : Real.log N ≤ Hf := by
    change Real.log N ≤ R^(64:ℝ) at hl
    rw [show (64:ℝ) = ((64:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hl
    exact hl.trans (pow_le_pow_right₀ hr₁ (by omega : 64 ≤ 64*(g+5)))
  have h₂ : Real.log (max 1 B) ≤ Hf := by
    apply hb.trans
    simpa only [pow_one] using pow_le_pow_right₀ hr₁ (by omega : 1 ≤ 64*(g+5))
  refine ⟨by positivity,?_⟩
  rw [pow_succ]
  change _ ≤ Hf * R
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (show 4 ≤ R by linarith) hp]

#print axioms trueOtherTotal
end Q484.Mixed
