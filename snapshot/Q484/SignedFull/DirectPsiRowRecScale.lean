import Q484.SignedFull.DirectPsiRowRec
import Q484.Scales.LogScale

namespace Q484.Signed.Direct
open Q484.Scales Filter

theorem psiRowRecScale (a : ℕ) :
    ∀ᶠ x : ℕ in atTop, let R := smoothR x
    ∀ (P : ℝ) (cut J D₀ q : ℕ) (H₁ G M R₀ : ℝ),
      (x:ℝ) ≤ P → P ≤ (x:ℝ)^2 → (cut:ℝ) ≤ P → (J:ℝ) ≤ P → (D₀:ℝ) ≤ P →
      H₁ ≤ P → 0 ≤ G → G ≤ R^a → 0 ≤ M → M ≤ R^a →
      Real.log R₀ ≤ R^a → Real.log q ≤ R^a →
      psiRowRecvHeight D₀ J q cut G H₁ M R₀ ≤ P*R^(a+8) := by
  filter_upwards [smooth_top.eventually (eventually_ge_atTop 2)] with x hr
  intro R P cut J D₀ q H₁ G M R₀ hx _ hc hj hd hh _ hg _ hm hl hq
  have hP : 0 ≤ P := (Nat.cast_nonneg x).trans hx
  have hR : (2:ℝ) ≤ R := hr
  have ha : 1 ≤ R^a := one_le_pow₀ (by linarith)
  have h4 : P*R^a ≤ P*(4*R^a) :=
    mul_le_mul_of_nonneg_left (by linarith) hP
  refine (psiRowRec_le D₀ J q cut G H₁ M R₀ (B := P*(4*R^a))
    (by positivity) (hh.trans ((le_mul_of_one_le_right hP ha).trans h4))
    ((mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg D₀)).trans
      ((mul_le_mul_of_nonneg_right hd (by positivity)).trans h4)) ?_
    ((mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg cut)).trans
      ((mul_le_mul_of_nonneg_right hc (by positivity)).trans h4))).trans ?_
  · exact (mul_le_mul_of_nonneg_left (show G+2*M+Real.log q ≤ 4*R^a by linarith)
      (Nat.cast_nonneg J)).trans (mul_le_mul_of_nonneg_right hj (by positivity))
  · have h8 : (32:ℝ) ≤ R^8 := by
      exact le_trans (by norm_num : (32:ℝ) ≤ 2^8) (pow_le_pow_left₀ (by norm_num) hR 8)
    rw [pow_add, ← mul_assoc]
    convert mul_le_mul_of_nonneg_left h8 (show 0 ≤ P*R^a by positivity) using 1 <;> ring

#print axioms psiRowRecScale
end Q484.Signed.Direct
