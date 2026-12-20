import Q484.ReceivingFull.GridAux
import Q484.Scales.Absorption
import Q484.Smooth.GlobalBoxesCard

namespace Q484.QuantTheta
open Q484.Scales Q484.Smooth Q484.ReceivingFull Filter
set_option maxHeartbeats 2200000

private theorem towerTorusAux {m D : ℕ → ℕ} (h : PaperScale m D) (l : ℕ) :
    ∀ᶠ j in atTop,
    let R := smoothR (m j)
    let J := jetOrder (m j)
    let card := (Fintype.card (JetIndex l (J+1)) : ℝ)
    let budget := (m j:ℝ) * R^110
    Real.log (J.factorial : ℝ) ≤ budget ∧
    (J:ℝ) * Real.log (max 1 (m j:ℝ)) ≤ budget ∧
    Real.log (card+1) ≤ budget ∧ Real.log card ≤ budget := by
  filter_upwards [h.jet_order, h.precision_square 0 ((40:ℕ):ℝ),
    gridAux h (3*l+1) (z:=64) le_rfl, gridAux h 2 (z:=64) le_rfl,
    h.m_top.eventually (eventually_ge_atTop 2)] with j hj hj' hc hl hm
  intro R J card budget
  have hr : 100 ≤ R := hc.1
  have hr₁ : 1 ≤ R := by linarith
  have hm₁ : 1 ≤ m j := by omega
  have hm' : 1 ≤ (m j:ℝ) := by exact_mod_cast hm₁
  have hJ : J ≤ m j ^ 2 := by
    apply Nat.ceil_le.mpr
    simpa only [precision,mul_zero,Real.rpow_zero,mul_one,Real.rpow_natCast,Nat.cast_pow] using hj'
  have hlog : Real.log ((m j ^ 2:ℕ):ℝ) ≤ R^64 := by
    simpa only [Real.rpow_ofNat] using hl.2.1
  have hsmall : (J:ℝ) * Real.log ((m j ^ 2:ℕ):ℝ) ≤ budget := by
    refine (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg J)).trans ?_
    refine (mul_le_mul_of_nonneg_right hj.2 (by positivity : 0 ≤ R^64)).trans ?_
    calc
      _ = (m j:ℝ)*(2*R^104) := by ring
      _ ≤ (m j:ℝ)*(R*R^104) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (Nat.cast_nonneg _)
      _ ≤ budget := by
        rw [← pow_succ']
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr₁ (by norm_num)) (Nat.cast_nonneg _)
  have hcard : card + 1 ≤ ((m j ^ (3*l+1) : ℕ) : ℝ) := by
    have h₁ : J + 1 ≤ m j ^ 3 := by
      rw [pow_succ]
      have hx := Nat.mul_le_mul_left (m j ^ 2) hm
      have hy : 1 ≤ m j ^ 2 := one_le_pow₀ hm₁
      omega
    have h₂ := (jetIndex_card_le_pow l (J+1)).trans (Nat.pow_le_pow_left h₁ l)
    rw [← pow_mul] at h₂
    have h₃ : Fintype.card (JetIndex l (J+1)) + 1 ≤ m j ^ (3*l+1) := by
      rw [pow_succ]
      have hx := Nat.mul_le_mul_left (m j ^ (3*l)) hm
      have hy : 1 ≤ m j ^ (3*l) := one_le_pow₀ hm₁
      omega
    unfold card
    exact_mod_cast h₃
  have hcost : Real.log (card+1) ≤ budget := by
    have h₁ : Real.log ((m j ^ (3*l+1):ℕ):ℝ) ≤ R^64 := by
      simpa only [Real.rpow_ofNat] using hc.2.1
    refine ((Real.log_le_log (by unfold card; positivity) hcard).trans h₁).trans ?_
    exact (pow_le_pow_right₀ hr₁ (by norm_num : 64 ≤ 110)).trans
      (le_mul_of_one_le_left (by positivity) hm')
  refine ⟨?_,?_,hcost,?_⟩
  · have hf : (J.factorial:ℝ) ≤ (((m j ^ 2 : ℕ):ℝ))^J := by
      exact_mod_cast (Nat.factorial_le_pow J).trans (Nat.pow_le_pow_left hJ J)
    refine (Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos J)) hf).trans ?_
    rw [Real.log_pow]
    exact hsmall
  · rw [max_eq_right hm']
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans_le hm')
      (Nat.cast_le.mpr (Nat.le_self_pow (by norm_num : 2 ≠ 0) (m j)))) (Nat.cast_nonneg J)).trans hsmall
  · have h₀ : 0 ≤ card := Nat.cast_nonneg _
    rcases h₀.eq_or_lt with he|ht
    · rw [← he, Real.log_zero]
      unfold budget
      positivity
    exact (Real.log_le_log ht (by linarith : card ≤ card+1)).trans hcost

theorem towerTorusGrowth {m D : ℕ → ℕ} (h : PaperScale m D) (l a t w : ℕ)
    (T : Type) [Fintype T] {Htor : ℝ} (htor : 0 ≤ Htor) :
    ∀ᶠ j in atTop,
    let R := smoothR (m j)
    let J := jetOrder (m j)
    let card := (Fintype.card (JetIndex l (J+1)) : ℝ)
    let U := (Fintype.card T:ℝ) * m j
    let V := (m j:ℝ)
    let t₁ := max (max a t) (max w 110) + 3
    ∀ (H L reg : ℝ) {I : Type} (a₀ : I → ℝ),
      0 ≤ H → H ≤ V * R^a → L ≤ V * R^t → reg ≤ V * R^t →
      (∀ i, a₀ i ≤ R^w) →
      let Hfirst := H + (Real.log (J.factorial : ℝ) + J * Real.log (max 1 V)) + Real.log (card+1)
      let torus := U * Htor + Real.log (J.factorial : ℝ) + J * Real.log (max 1 V)
      let height := Hfirst + torus + Real.log (card+1)
      let Hbudget := (reg + torus + Real.log card) / Real.log 2
      0 ≤ height ∧ height ≤ V * R^t₁ ∧ Hbudget ≤ V * R^t₁ ∧
      ∀ i, (L + (U*a₀ i + J * Real.log (max 1 V)) + Real.log card) / Real.log 2 ≤ V * R^t₁ := by
  have top := smooth_top.comp h.m_top
  filter_upwards [towerTorusAux h l,top.eventually (eventually_ge_atTop 20),
    top.eventually (eventually_ge_atTop (Fintype.card T:ℝ)),
    top.eventually (eventually_ge_atTop Htor)] with j hj hr hc ht
  intro R J card U V t₁ H L reg I a₀ hH hH' hL hreg ha Hfirst torus height Hbudget
  let d := max (max a t) (max w 110)
  let P := V * R^(d+2)
  change 20 ≤ R at hr
  change (Fintype.card T:ℝ) ≤ R at hc
  change Htor ≤ R at ht
  have hr₁ : 1 ≤ R := by linarith
  have hv : 0 ≤ V := Nat.cast_nonneg _
  have hP : 0 ≤ P := by unfold P; positivity
  have le (k : ℕ) (hk : k ≤ d+2) : V * R^k ≤ P :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr₁ hk) hv
  have hf := hj.1.trans (le 110 (by unfold d; omega))
  have hm := hj.2.1.trans (le 110 (by unfold d; omega))
  have hc₁ := hj.2.2.1.trans (le 110 (by unfold d; omega))
  have hc₂ := hj.2.2.2.trans (le 110 (by unfold d; omega))
  have HH := hH'.trans (le a (by unfold d; omega))
  have LL := hL.trans (le t (by unfold d; omega))
  have rr := hreg.trans (le t (by unfold d; omega))
  have uh : U * Htor ≤ P := by
    change (Fintype.card T:ℝ) * V * Htor ≤ P
    rw [mul_comm _ V, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hc ht htor (by positivity)) hv).trans
      (by rw [← sq]; exact le 2 (by omega))
  have hlim : 20*P ≤ V*R^t₁ := by
    change 20*P ≤ V*R^((d+2)+1)
    rw [pow_succ, ← mul_assoc V]
    exact (mul_comm 20 P).le.trans (mul_le_mul_of_nonneg_left hr hP)
  have hlog : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have limit : 10*P ≤ V*R^t₁ * Real.log 2 := by
    linarith only [mul_le_mul hlim hlog (by norm_num) (by positivity)]
  have tl : torus ≤ 3*P := by unfold torus; linarith only [uh,hf,hm]
  refine ⟨?_,?_,?_,?_⟩
  · have h₁ := Real.log_nonneg (show 1 ≤ (J.factorial:ℝ) by exact_mod_cast Nat.factorial_pos J)
    have h₂ := Real.log_nonneg (le_max_left (1:ℝ) V)
    have h₃ := Real.log_nonneg (show 1 ≤ card+1 by unfold card; simp)
    have hu : 0 ≤ U := by unfold U; positivity
    unfold height Hfirst torus
    positivity
  · unfold height Hfirst
    linarith only [HH,hf,hm,hc₁,tl,hlim,hP]
  · apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
    linarith only [rr,tl,hc₂,limit,hP]
  · intro i
    have ua : U*a₀ i ≤ P := by
      refine (mul_le_mul_of_nonneg_left (ha i) (by unfold U; positivity : 0 ≤ U)).trans ?_
      change (Fintype.card T:ℝ) * V * R^w ≤ P
      rw [mul_comm _ V, mul_assoc]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ R^w)) hv).trans ?_
      rw [← pow_succ']
      exact le (w+1) (by unfold d; omega)
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
    linarith only [LL,ua,hm,hc₂,limit,hP]

#print axioms towerTorusGrowth
end Q484.QuantTheta
