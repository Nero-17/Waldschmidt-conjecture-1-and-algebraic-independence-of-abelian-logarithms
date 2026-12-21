import Q484.ReceivingFull.SelectScale
import Q484.ReceivingFull.GridAux

namespace Q484.Mixed
open Q484.Scales Q484.ReceivingFull Filter
set_option maxHeartbeats 2000000

theorem trueOtherScale {m D : ℕ → ℕ} (h : PaperScale m D)
    (k n g : ℕ) (H G : ℝ) :
    ∀ᶠ j in atTop, let R := smoothR (m j)
    let N := m j ^ k
    let t := ⌈R^31⌉₊^2
    H * (1 + Real.log N) + (Fintype.card (Option (Fin n)) : ℝ) *
      (t.choose (g+1) : ℝ) * G ≤ R^(64*(g+5)) := by
  have top := smooth_top.comp h.m_top
  filter_upwards [gridAux h k (z := 64) le_rfl,
    top.eventually (eventually_ge_atTop H),
    top.eventually (eventually_ge_atTop G),
    top.eventually (eventually_ge_atTop (Fintype.card (Option (Fin n)) : ℝ)),
    h.m_top.eventually (eventually_ge_atTop 1)] with j aux hh hg hc hm
  intro R N t
  obtain ⟨hr,hl,ht,_⟩ := aux
  change 100 ≤ R at hr
  change H ≤ R at hh
  change G ≤ R at hg
  change (Fintype.card (Option (Fin n)) : ℝ) ≤ R at hc
  have hy : R ≤ R^(64:ℝ) := Real.self_le_rpow_of_one_le (by linarith) (by norm_num)
  have hn : 0 ≤ Real.log N := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ N from one_le_pow₀ hm))
  have hz : (0:ℝ) ≤ R^(64:ℝ) := by linarith
  have h₁ := (selection_terms g t (hr.trans hy) ht (hh.trans hy) (hg.trans hy)
    (hc.trans hy) (by positivity) (height := 0) hz hl hn (point := 0) hz).2.1
  rw [pow_mul]
  have he : R^(64:ℕ) = R^(64:ℝ) := by norm_cast
  rw [he]
  exact (le_add_of_nonneg_right hn).trans (by simpa only [zero_mul,add_zero] using h₁)

#print axioms trueOtherScale
end Q484.Mixed
