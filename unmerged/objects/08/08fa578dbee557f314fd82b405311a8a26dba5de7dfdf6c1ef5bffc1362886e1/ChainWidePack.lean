import Q484.HeightComplex.MarkedPack
namespace Q484.Height
open Q484.Scales Q484.MovingCompare Filter
theorem hpWidePack {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    (d k w v c : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∀ᶠ i in atTop,
      let m := seq i
      let P := (m:ℝ)*((deg i:ℝ)^((1+θ)/2))^(2*exponent d k)
      (m:ℝ) ≤ P ∧ P*smoothR m^(w+v+50) ≤ (m:ℝ)^2 ∧
      1 + 2 * ((c+2 : ℕ) : ℝ) ≤ 1 * smoothR m := by
  filter_upwards [hpMarkedPack scale d k (w+v) hθ,
    (smooth_top.comp scale.m_top).eventually
      (eventually_ge_atTop (1 + 2 * ((c+2 : ℕ) : ℝ)))] with i hi hr
  intro m P
  change 1 + 2 * ((c+2 : ℕ) : ℝ) ≤ smoothR m at hr
  have hr' : 1 ≤ smoothR m := by linarith [Nat.cast_nonneg (α := ℝ) (c+2)]
  refine ⟨hi.1, ?_, by simpa using hr⟩
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr' (show w+v+50 ≤ w+v+154+50 by omega))
    ((Nat.cast_nonneg _).trans hi.1)).trans hi.2
#print axioms hpWidePack
end Q484.Height
