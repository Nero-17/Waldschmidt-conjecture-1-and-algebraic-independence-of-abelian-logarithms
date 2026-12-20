import Q484.HeightFull.ChosenPsiCutLog
import Q484.HeightFull.ChosenStageLogPrice
namespace Q484.Signed.Direct
open Q484.Height Q484.Scales Filter
set_option maxHeartbeats 1200000

theorem psiStageCutPrice (C₁ : ℝ) (hc : 1 ≤ C₁) (a b : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ {P G : ℝ} {D bits : ℕ},
      let R := smoothR m
      let cut := ⌈C₁*P⌉₊
      (m:ℝ) ≤ P → P*R^a ≤ (m:ℝ)^2 → 0 ≤ G →
      (D:ℝ) ≤ (m:ℝ)*R^(b+7) → G + bits * Real.log 2 ≤ (m:ℝ)*R^(b+7) →
      (cut:ℝ) ≤ P*R^2 ∧
      ((2*cut+D:ℕ):ℝ) ≤ P*R^(b+8) ∧
      (bits:ℝ)*Real.log 2 + ((cut:ℝ)*Real.log 24 +
        3*Real.log ((2*cut).factorial:ℝ)) ≤ P*R^(b+8) := by
  filter_upwards [chosenStageLogPrice C₁ hc a,eventually_ge_atTop 1,
    smooth_top.eventually (eventually_ge_atTop 3)] with m hlog hm hr
  intro P G D bits R cut hP hsize hG hd hbits
  have hp : 1 ≤ P := (Nat.one_le_cast.mpr hm).trans hP
  have hr3 : 3 ≤ R := hr
  have hr1 : 1 ≤ R := by linarith
  obtain ⟨hk,hl⟩ := hlog hP hsize
  have hcut : (cut:ℝ) ≤ P*R^2 := hk
  have hcost := (psi_cut_log hc hp).trans hl
  have hmain := mul_le_mul_of_nonneg_right hP (pow_nonneg (show 0 ≤ R by linarith) (b+7))
  have htwo := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1
    (show 2 ≤ b+7 by omega)) (show 0 ≤ P by linarith)
  have hfour := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1
    (show 4 ≤ b+7 by omega)) (show 0 ≤ P by linarith)
  have hthree : P*R^(b+7)*3 ≤ P*R^(b+8) := by
    rw [show R^(b+8)=R^(b+7)*R from pow_succ _ _,←mul_assoc]
    exact mul_le_mul_of_nonneg_left hr3 (show 0 ≤ P*R^(b+7) by positivity)
  have hfee : (cut:ℝ)*Real.log 24+3*Real.log ((2*cut).factorial:ℝ) ≤ P*R^4 := hcost
  refine ⟨hcut,?_,?_⟩
  · push_cast
    linarith only [hcut,hd,hmain,htwo,hthree]
  · linarith only [hfee,hfour,hbits,hG,hmain,hthree,
      show 0 ≤ P*R^(b+7) by positivity]

#print axioms psiStageCutPrice
end Q484.Signed.Direct
