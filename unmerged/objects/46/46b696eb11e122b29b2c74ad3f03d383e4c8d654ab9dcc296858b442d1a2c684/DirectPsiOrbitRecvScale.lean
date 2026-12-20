import Q484.Scales.Paper
namespace Q484.Signed.Direct
open Q484.Scales Filter

theorem psiOrbitRecvScale {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    (q : ℕ) (H : ℝ) (a₀ : ℕ) :
    ∀ᶠ i in atTop, let R := smoothR (seq i)
    ∀ a : ℕ, a₀+1 ≤ a → ∀ U : ℝ, U ≤ R^a₀ →
      U ≤ R^a ∧ Real.log (8+H+H^2) + 3*U + Real.log q ≤ R^a ∧ R^a ≤ R^a := by
  filter_upwards [(smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (4:ℝ)),
    (smooth_top.comp scale.m_top).eventually
      (eventually_ge_atTop (Real.log (8+H+H^2) + Real.log q + 3))] with i h h'
  intro R a ha U hU
  change 4 ≤ R at h
  change _ ≤ R at h'
  have hR : 1 ≤ R := by linarith
  refine ⟨hU.trans (pow_le_pow_right₀ hR (by omega)),?_,le_rfl⟩
  have hm := mul_le_mul_of_nonneg_right (one_le_pow₀ hR (n:=a₀)) (show 0 ≤ R-3 by linarith)
  have hpow : R^(a₀+1) ≤ R^a := pow_le_pow_right₀ hR ha
  rw [pow_succ] at hpow
  linarith

theorem psiOrbitRecvFixed {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    (q : ℕ) (H U : ℝ) :
    ∀ᶠ i in atTop, let R := smoothR (seq i)
    ∀ a : ℕ, 1 ≤ a → U ≤ R^a ∧
      Real.log (8+H+H^2) + 3*U + Real.log q ≤ R^a ∧ R^a ≤ R^a := by
  filter_upwards [(smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (1:ℝ)),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop U),
    (smooth_top.comp scale.m_top).eventually
      (eventually_ge_atTop (Real.log (8+H+H^2) + 3*U + Real.log q))] with i hr hu hm
  intro R a ha
  have he : R ≤ R^a := by simpa using (pow_le_pow_right₀ (show 1 ≤ R from hr) ha)
  exact ⟨hu.trans he,hm.trans he,le_rfl⟩
#print axioms psiOrbitRecvScale
#print axioms psiOrbitRecvFixed
end Q484.Signed.Direct
