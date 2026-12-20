import Q484.CompareFull.ReceiveLiftScale
namespace Q484.CompareFull
open Q484.Scales Q484.MovingCompare
set_option maxHeartbeats 1400000
theorem chosenSampledRates (m Δ d k C : ℕ) (hm : 1 ≤ m) (hδ : 1 ≤ Δ)
    (hr : 20 ≤ smoothR m) (hc : 192 ≤ C)
    {Y recvHeight cM cA : ℝ} (hy : Y ≤ (m:ℝ)*smoothR m^C)
    (hv : recvHeight ≤ (m:ℝ)*smoothR m^C)
    (hcm : ((C+71:ℕ):ℝ) ≤ cM) (hca : ((C+131:ℕ):ℝ) ≤ cA) :
    let R := smoothR m
    let M := (m:ℝ)*R^(C+71)
    let small := (m:ℝ)*R^((C+129:ℕ):ℝ)
    let W₀ := (m:ℝ)*R^((C+130:ℕ):ℝ)
    Y*R^70 ≤ small*Real.log 2 ∧ Y*R^70 ≤ small ∧
    20*W₀ ≤ ((m:ℝ)*(Δ:ℝ)^(2*exponent d k))*R^cA ∧
    M ≤ (m:ℝ)*R^cM ∧ 0 ≤ M ∧ Y*R^70 ≤ M ∧ recvHeight + R^192 ≤ M ∧
    (m:ℝ)*R^25 ≤ M := by
  intro R M small W₀
  have h20 : 20 ≤ R := hr
  have h1 : 1 ≤ R := by linarith
  have h0 : 0 < R := by linarith
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hpow (a b : ℕ) (h : a ≤ b) : (m:ℝ)*R^a ≤ (m:ℝ)*R^b :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 h) (Nat.cast_nonneg _)
  have hp (a : ℕ) : 20*((m:ℝ)*R^a) ≤ (m:ℝ)*R^(a+1) := by
    rw [pow_succ,← mul_assoc (m:ℝ) (R^a) R,mul_comm 20]
    exact mul_le_mul_of_nonneg_left h20 (by positivity)
  have hcost : Y*R^70 ≤ (m:ℝ)*R^(C+70) := by
    rw [pow_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hy (by positivity)
  have hsmall : small = (m:ℝ)*R^(C+129) := by unfold small; rw [Real.rpow_natCast]
  have he : 20*((m:ℝ)*R^(C+70)) ≤ small := by
    rw [hsmall]
    exact (hp _).trans (hpow _ _ (by omega))
  refine ⟨?_,hcost.trans ((hpow (C+70) (C+129) (by omega)).trans_eq hsmall.symm),?_,?_,?_,
    hcost.trans (hpow _ (C+71) (by omega)),?_,hpow _ _ (by omega)⟩
  · have hl : 1 ≤ 20*Real.log 2 := by linarith [Real.log_two_gt_d9]
    apply hcost.trans
    exact (le_mul_of_one_le_right (by positivity) hl).trans (by
      rw [← mul_assoc,mul_comm _ 20]
      exact mul_le_mul_of_nonneg_right he (Real.log_pos (by norm_num)).le)
  · unfold W₀
    rw [Real.rpow_natCast]
    apply (hp (C+130)).trans
    rw [← Real.rpow_natCast R (C+131)]
    exact mul_le_mul (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (Real.one_le_rpow (by exact_mod_cast hδ) (by unfold exponent; positivity)))
      (Real.rpow_le_rpow_of_exponent_le h1 hca) (by positivity) (by positivity)
  · unfold M
    rw [← Real.rpow_natCast R (C+71)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 hcm) (by positivity)
  · unfold M; positivity
  · have hh : R^192 ≤ (m:ℝ)*R^C := (pow_le_pow_right₀ h1 hc).trans
      (le_mul_of_one_le_left (by positivity) hm')
    have hv' : recvHeight ≤ (m:ℝ)*R^C := hv
    apply le_trans _ ((hp C).trans (hpow _ (C+71) (by omega)))
    linarith [show 0 ≤ (m:ℝ)*R^C by positivity]
#print axioms chosenSampledRates
end Q484.CompareFull

