import Q484.Refs25.Assemble

open NumberField
open scoped Classical

namespace Q484.Refs25

variable {K : Type} [Field K] [NumberField K]

noncomputable def archRealCenter (c : InfinitePlace K → ℂ) (w : InfinitePlace K) : ℂ :=
  if w.IsReal then ((c w).re : ℂ) else c w

theorem archRealCenter_admissible (c : InfinitePlace K → ℂ) :
    ∀ w, w.IsReal → (archRealCenter c w).im = 0 := by
  intro w hw
  simp [archRealCenter, hw]

theorem archRealCenter_eq (c : InfinitePlace K → ℂ)
    (hc : ∀ w, w.IsReal → (c w).im = 0) : archRealCenter c = c := by
  funext w
  by_cases hw : w.IsReal
  · rw [archRealCenter, if_pos hw]
    exact Complex.ext rfl (by simp [hc w hw])
  · simp [archRealCenter, hw]

theorem archRealCenter_contract (c : InfinitePlace K → ℂ)
    (w : InfinitePlace K) (x : ℝ) :
    ‖(x : ℂ) - archRealCenter c w‖ ≤ ‖(x : ℂ) - c w‖ := by
  by_cases hw : w.IsReal
  · rw [archRealCenter, if_pos hw, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    simpa only [Complex.sub_re, Complex.ofReal_re] using
      Complex.abs_re_le_norm ((x : ℂ) - c w)
  · simp [archRealCenter, hw]

theorem archRealCenter_ball_iff (c : InfinitePlace K → ℂ)
    (hc : ∀ w, w.IsReal → (c w).im = 0) (r : InfinitePlace K → ℝ) (x : K) :
    (∀ w : InfinitePlace K, ‖w.embedding x - archRealCenter c w‖ ≤ r w) ↔
      ∀ w : InfinitePlace K, ‖w.embedding x - c w‖ ≤ r w := by
  rw [archRealCenter_eq c hc]

end Q484.Refs25
