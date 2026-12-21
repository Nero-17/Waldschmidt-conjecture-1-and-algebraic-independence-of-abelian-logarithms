import Mathlib

namespace Q484.Signed.Direct
noncomputable section
variable (D₀ J q cut : ℕ) (G H₁ M R₀ : ℝ)

def psiRowRecvHeight : ℝ :=
  (H₁ + D₀*M + J*(G + 2*M + Real.log q) + cut*Real.log R₀) / Real.log 2

theorem psiRowRec (hq : 1 ≤ q) (hG : 0 ≤ G) (hH : 0 ≤ H₁) (hM : 0 ≤ M)
    (hR : 1 ≤ R₀) :
    0 ≤ psiRowRecvHeight D₀ J q cut G H₁ M R₀ ∧
    Real.exp (H₁ + D₀*M + J*(G + 2*M + Real.log q)) * R₀^cut ≤
      (2:ℝ)^psiRowRecvHeight D₀ J q cut G H₁ M R₀ := by
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hl := Real.log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast hq)
  have hr := Real.log_nonneg hR
  unfold psiRowRecvHeight
  constructor
  · positivity
  · rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), mul_div_cancel₀ _ h₂.ne',
      Real.exp_add _ ((cut:ℝ)*Real.log R₀), ← Real.log_pow,
      Real.exp_log (pow_pos (lt_of_lt_of_le zero_lt_one hR) cut)]

theorem psiRowRec_le {B : ℝ} (hB : 0 ≤ B) (hH : H₁ ≤ B) (hD : D₀*M ≤ B)
    (hJ : J*(G + 2*M + Real.log q) ≤ B) (hc : cut*Real.log R₀ ≤ B) :
    psiRowRecvHeight D₀ J q cut G H₁ M R₀ ≤ 8*B := by
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr
  have h₂ : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith [mul_le_mul_of_nonneg_left h₂ hB]

#print axioms psiRowRec
#print axioms psiRowRec_le
end
end Q484.Signed.Direct
