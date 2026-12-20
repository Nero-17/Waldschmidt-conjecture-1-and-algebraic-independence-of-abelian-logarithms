import Q484.SingleCrystal.StreamHalfScale
namespace Q484.SingleCrystal
open Q484.Scales Filter
theorem streamHalfSlack {m D : ℕ → ℕ} (h : PaperScale m D) (k p b₀ a₀ : ℕ)
    {a : ℝ} (ha : 0 < a) (prime : ℕ) [Fact prime.Prime]
    (Base : Type) [Field Base] [NumberField Base] :
    ∀ᶠ i in atTop,
      let P := precision a (m i) (D i)
      let M := (m i:ℝ)*smoothR (m i)^(b₀+a₀+271)
      M*p ≤ 40*(P-P/2) := by
  filter_upwards [streamHalfScale h k p ha (c := ((b₀+a₀+271+1 : ℕ) : ℝ))
      (Nat.cast_nonneg _) prime Base,
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop (p:ℝ))] with i hs hr
  intro P M
  change (p:ℝ) ≤ smoothR (m i) at hr
  have hR := (Nat.cast_nonneg (α:=ℝ) p).trans hr
  let W := (m i:ℝ)*smoothR (m i)^((b₀+a₀+271+1 : ℕ) : ℝ)
  have hw : M*p ≤ W := by
    unfold W
    rw [Real.rpow_natCast, pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hr (by unfold M; positivity)
  have hw0 : 0 ≤ W := by unfold W; positivity
  exact (hs 0 0 (M*p) 0 0 (Nat.zero_le _) (by simpa only [Nat.cast_zero] using hw0)
    hw hw0 hw0).1
#print axioms streamHalfSlack
end Q484.SingleCrystal
