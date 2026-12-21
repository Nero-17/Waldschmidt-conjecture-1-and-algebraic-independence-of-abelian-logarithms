import Q484.Refs25.Assemble

open NumberField
open scoped ComplexConjugate

namespace Q484.Refs25

variable {K : Type} [Field K] [NumberField K]

theorem ballCenter_conj_real (c : InfinitePlace K → ℂ)
    (hc : ∀ w, w.IsReal → (c w).im = 0)
    (w : InfinitePlace K) (hw : w.IsReal) : conj (c w) = c w := by
  apply Complex.ext
  · simp
  · simp [hc w hw]

theorem ballDistance_conj (w : InfinitePlace K) (x : K) (z : ℂ) :
    ‖conj (w.embedding x) - conj z‖ = ‖w.embedding x - z‖ := by
  rw [← map_sub, Complex.norm_conj]

theorem ballBounds_bothRepresentatives (x : K)
    (c : InfinitePlace K → ℂ) (r : InfinitePlace K → ℝ) :
    (∀ w : InfinitePlace K, ‖w.embedding x - c w‖ ≤ r w) ↔
    (∀ w : InfinitePlace K, ‖w.embedding x - c w‖ ≤ r w ∧
      ‖conj (w.embedding x) - conj (c w)‖ ≤ r w) := by
  constructor
  · intro h w
    exact ⟨h w, (ballDistance_conj w x (c w)).le.trans (h w)⟩
  · exact fun h w => (h w).1

theorem ballDistance_realCenter (c : InfinitePlace K → ℂ)
    (hc : ∀ w, w.IsReal → (c w).im = 0)
    (w : InfinitePlace K) (hw : w.IsReal) (x : K) :
    ‖conj (w.embedding x) - c w‖ = ‖w.embedding x - c w‖ := by
  simpa only [ballCenter_conj_real c hc w hw] using ballDistance_conj w x (c w)

end Q484.Refs25
