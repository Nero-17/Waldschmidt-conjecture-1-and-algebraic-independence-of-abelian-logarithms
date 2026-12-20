import Q484.HeightFull.ChosenSignedPsiPower
import Q484.HeightFull.ChosenSignedPsiPrice
import Q484.Smooth.GlobalBoxesCard
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Smooth
set_option maxHeartbeats 1200000
theorem finalJetPsi_total_power {T R x y z H L : ℝ} {n vars d J deg : ℕ}
    (hT : 1 ≤ T) (hR : 1 ≤ R) (hn : (n:ℝ) ≤ R) (hv : (vars:ℝ) ≤ R)
    (hd : (d:ℝ) ≤ T) (hj : (J:ℝ) ≤ T) (hg : (deg:ℝ) ≤ T)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hxr : x ≤ (2:ℝ)^R) (hyr : y ≤ (2:ℝ)^R) (hzr : z ≤ (2:ℝ)^R)
    (hlr : L ≤ (2:ℝ)^R) (hht : H ≤ (2:ℝ)^T)
    (hjr : (J:ℝ)+1 ≤ (2:ℝ)^R) (hgr : (deg:ℝ)+1 ≤ (2:ℝ)^R) :
    (Fintype.card (JetIndex n J) : ℝ) * ((((deg:ℝ)+1)^vars) *
      (((J:ℝ)+1)^n * (x^J * H * y^(d+J*4)) *
        (((J:ℝ)+1)^n * (2:ℝ)^deg * (1*z^J) * L^J)) * L^deg) ≤ (2:ℝ)^(16*T*R^2) := by
  have h₂ : (0:ℝ) < 2 := by norm_num
  have powR {v : ℝ} (a : ℕ) (hv : 0 ≤ v) (h : v ≤ (2:ℝ)^R) :
      v^a ≤ (2:ℝ)^((a:ℝ)*R) := by
    rw [mul_comm (a:ℝ) R, Real.rpow_mul_natCast h₂.le]
    exact pow_le_pow_left₀ hv h _
  have card : (Fintype.card (JetIndex n J) : ℝ) ≤ (2:ℝ)^((n:ℝ)*R) :=
    (show (Fintype.card (JetIndex n J) : ℝ) ≤ (J:ℝ)^n by exact_mod_cast jetIndex_card_le_pow n J).trans
      (powR n (Nat.cast_nonneg _) (le_trans (by linarith) hjr))
  have ha := finalJetPsi_power J (d+J*4) hx hy hH hxr hyr hht
  push_cast at ha
  have he := finalJetPsi_extra_power n deg J (by positivity) hz hL hjr hzr hlr
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (chosen_signed_psi_price hT hR hn hv hd hj hg))
  rw [Real.rpow_add h₂, Real.rpow_add h₂, Real.rpow_add h₂, Real.rpow_add h₂, Real.rpow_add h₂]
  exact mul_le_mul card (mul_le_mul (mul_le_mul (powR vars (by positivity) hgr)
    (mul_le_mul (mul_le_mul (powR n (by positivity) hjr) ha (by positivity) (by positivity))
      he (by positivity) (by positivity)) (by positivity) (by positivity))
    (powR deg hL hlr) (by positivity) (by positivity)) (by positivity) (by positivity)
#print axioms finalJetPsi_total_power
end Q484.Signed.Direct
