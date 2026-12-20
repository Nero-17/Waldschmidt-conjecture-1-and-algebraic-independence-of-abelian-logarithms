import Q484.Katz.Entry77RightScale
namespace Q484.Katz
open Q484.Stopping Q484.Scales Q484.Smooth Q484.Compression Q484.Upper Filter
open scoped Classical

def entry77LocalBounds (m deg k : ℕ) (α r left right : ℝ) : Prop :=
  let scale := Q484.Scales.precision α m deg / 2
  let local₀ := max 0 (max left right)
  let prec₀ := scale + local₀*k/40
  0 ≤ local₀ ∧ local₀*k ≤ 40*(prec₀-scale) ∧
  (2:ℝ)^left ≤ (2:ℝ)^local₀ ∧ (2:ℝ)^right ≤ (2:ℝ)^local₀ ∧
  local₀*(k+1) ≤ (m:ℝ)*smoothR m^r

theorem entry77LocalScaleBound (m deg k : ℕ) (α r left right : ℝ)
    (hr : 42 ≤ r) (hR : 1 ≤ smoothR m)
    (hl : left*((k:ℝ)+1) ≤ (m:ℝ)*smoothR m^r)
    (hq : right*((k:ℝ)+1) ≤ (m:ℝ)*smoothR m^42) :
    entry77LocalBounds m deg k α r left right := by
  unfold entry77LocalBounds
  intro scale local₀ prec₀
  refine ⟨le_max_left _ _, ?_, Real.rpow_le_rpow_of_exponent_le (by norm_num)
    ((le_max_left _ _).trans (le_max_right _ _)), Real.rpow_le_rpow_of_exponent_le
    (by norm_num) ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  · dsimp only [prec₀]
    exact le_of_eq (by ring)
  · have h : smoothR m^42 ≤ smoothR m^r := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num; exact hr)
    have h₀ := (smoothR_pos m)
    dsimp only [local₀]
    rw [max_mul_of_nonneg _ _ (by positivity), max_mul_of_nonneg _ _ (by positivity), zero_mul]
    exact max_le (by positivity) (max_le hl (hq.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))))

theorem entry77LocalScale {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    (p len k d : ℕ) (α r : ℝ) (hr : 42 ≤ r) :
    ∀ᶠ i in atTop,
    let m := seq i
    let β := Fin ⌈X m^3⌉₊
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    ∀ J ≤ jetOrder m, ∀ left : ℝ, left*((len:ℝ)+1) ≤ (m:ℝ)*smoothR m^r →
      entry77LocalBounds m (deg i) len α r left
        (Real.logb 2 p * ((J+full.card*(m-1) : ℕ):ℝ)) := by
  filter_upwards [entry77RightScale scale p len k d,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with i h hR
  intro m β P₁ full J hj left hl
  exact entry77LocalScaleBound _ _ _ _ _ _ _ hr hR hl (h J hj)

#print axioms entry77LocalScale
end Q484.Katz
