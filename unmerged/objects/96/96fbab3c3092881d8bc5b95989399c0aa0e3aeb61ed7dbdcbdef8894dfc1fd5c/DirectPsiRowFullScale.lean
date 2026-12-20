import Q484.SignedFull.DirectPsiRowPriceScale
import Q484.SignedFull.DirectPsiRowCountScale
import Q484.SignedFull.DirectPsiRowRecScale
namespace Q484.Signed.Direct
open Q484.Scales Filter
set_option maxHeartbeats 1200000
theorem psiRowFullScale (m r d a : ℕ) : ∀ᶠ x : ℕ in atTop,
    let R := smoothR x
    ∀ (P : ℝ) (cut J D₀ q : ℕ) (Q₀ H₀ H₁ X₂ M G Z₁ L R₀ : ℝ),
    (x:ℝ) ≤ P → P ≤ (x:ℝ)^2 → (cut:ℝ) ≤ P → (J:ℝ) ≤ P → (D₀:ℝ) ≤ P →
    Q₀ ≤ P → H₀ ≤ P → H₁ ≤ P → 0 ≤ X₂ → X₂ ≤ R^a → 0 ≤ M → M ≤ R^a →
    0 ≤ G → G ≤ R^a → Z₁ ≤ R^a → 1 ≤ L → Real.log L ≤ R^a →
    Real.log R₀ ≤ R^a → Real.log q ≤ R^a →
    let price := Q₀ + D₀*(X₂+M) + J*(G + 2*(X₂+M)) + Real.log (J.factorial:ℝ) + cut*Z₁
    let growth := H₀ + Real.log (((D₀:ℝ)+1)^r) +
      J * (G + Real.log ((((r:ℝ)+1)*((2:ℝ)+1)^r) * (((D₀+J*2:ℕ):ℝ)+1)))
    let s := psiRowCount m r cut d J D₀ growth M L
    let Y := P*R^(a+9)
    P ≤ Y ∧ price+s ≤ Y*Real.log 2 ∧ s ≤ Y*Real.log 2 ∧
      psiRowRecvHeight D₀ J q cut G H₁ X₂ R₀ ≤ Y := by
  filter_upwards [psiRowPriceScale a,psiRowCount_scale m r d a,psiRowRecScale a,
    smooth_top.eventually (eventually_ge_atTop 2)] with x hp hc hr hR
  intro R P cut J D₀ q Q₀ H₀ H₁ X₂ M G Z₁ L R₀ hx hx' hcut hj hd hQ hH hH' hX₀ hX hM₀ hM
    hG₀ hG hZ hL₀ hL hR₀ hq price growth s Y
  have h2 : 2 ≤ R := hR
  have hP := (Nat.cast_nonneg x).trans hx
  have ph : price ≤ (P*R^(a+8))*Real.log 2 :=
    hp P cut J D₀ Q₀ X₂ M G Z₁ hx hx' hcut hj hd hQ hX hM hG hZ
  have sh : s ≤ (P*R^(a+8))*Real.log 2 :=
    hc P cut J D₀ H₀ M G L hx hx' hcut hj hd hH hM₀ hM hG₀ hG hL₀ hL
  have hy : 2*(P*R^(a+8)) ≤ Y := by
    unfold Y
    rw [pow_succ R (a+8),← mul_assoc P,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hy' : P*R^(a+8) ≤ Y := by linarith [show 0 ≤ P*R^(a+8) by positivity]
  refine ⟨(le_mul_of_one_le_right hP (one_le_pow₀ (by linarith : 1 ≤ R))).trans hy',?_,
    sh.trans (mul_le_mul_of_nonneg_right hy' (by positivity)),?_⟩
  · exact (add_le_add ph sh).trans (by rw [← two_mul,← mul_assoc];exact mul_le_mul_of_nonneg_right hy (by positivity))
  · exact (hr P cut J D₀ q H₁ G X₂ R₀ hx hx' hcut hj hd hH' hG₀ hG hX₀ hX hR₀ hq).trans hy'
#print axioms psiRowFullScale
end Q484.Signed.Direct
