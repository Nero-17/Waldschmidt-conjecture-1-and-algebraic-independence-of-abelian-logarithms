import Q484.HeightFull.MarkedHeightScale
namespace Q484.HeightFull
open Q484.Scales Real Filter
set_option maxHeartbeats 700000
theorem markedAwayScale {m deg : ℕ → ℕ} (h : PaperScale m deg)
    (k M M₀ : ℕ) (hm : 0 < M) (hm₀ : 0 < M₀)
    {B P D : ℝ} (hb : 0 ≤ B) (hp : 0 ≤ P) (hd : 0 ≤ D) :
    ∀ᶠ n in atTop, ∀ w : ℕ, 3 ≤ w → ∀ R : ℝ, 0 ≤ R → R ≤ smoothR (m n)^2 →
    let N := m n ^ k
    let cost := R+B*(1+log (M*N:ℕ))+4*(log M₀+2*log (M*N:ℕ))+P+66*D+15*log (M*N:ℕ)
    0 ≤ cost ∧ cost ≤ smoothR (m n)^w := by
  have hM := Real.log_nonneg (show (1:ℝ) ≤ M by exact_mod_cast hm)
  have hM₀ := Real.log_nonneg (show (1:ℝ) ≤ M₀ by exact_mod_cast hm₀)
  let C := (B+23)*(1+log M)+4*log M₀+P+66*D
  have hc : 0 ≤ C := by unfold C; positivity
  filter_upwards [markedHeightScale h k hc,h.m_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 2)] with n scale hn hs
  intro w hw R hr hR N cost
  change 2 ≤ smoothR (m n) at hs
  have hN : 0 < N := Nat.one_le_pow _ _ hn
  have lx := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hN)
  have lm := Real.log_nonneg (show (1:ℝ) ≤ (↑(M*N):ℝ) by exact_mod_cast mul_pos hm hN)
  refine ⟨by unfold cost; positivity,?_⟩
  calc
    cost ≤ R + C*(1+log N) := by
      unfold cost C
      rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
      have nn : 0 ≤ ((B+23)*log M+4*log M₀+P+66*D)*log N := by positivity
      linarith
    _ ≤ smoothR (m n)^2 + smoothR (m n)^2 := add_le_add hR (scale.2 2 le_rfl)
    _ ≤ smoothR (m n)^3 := by
      rw [pow_succ _ 2,← two_mul,mul_comm 2]
      exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ ≤ _ := pow_le_pow_right₀ (by linarith) hw
#print axioms markedAwayScale
end Q484.HeightFull
