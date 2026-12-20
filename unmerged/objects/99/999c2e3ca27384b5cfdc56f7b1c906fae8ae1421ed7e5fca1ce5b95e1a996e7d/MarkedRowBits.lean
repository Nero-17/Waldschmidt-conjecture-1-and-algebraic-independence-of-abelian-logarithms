import Q484.MixedFull.TrueTorusJoint
import Q484.MixedFull.TrueGridCosts

namespace Q484.Mixed
open Q484.Local Q484.AddChange NumberField
set_option maxHeartbeats 3000000

variable {F : Type} [Field F] [NumberField F]

theorem costToBits (s : Finset (FinitePlace F)) (f : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ) :
    coefficientCost s (fun v => f v / Real.log 2) (fun v => a v / Real.log 2) =
      coefficientCost s f a / Real.log 2 := by
  rw [coefficientCost,coefficientCost,add_div,Finset.sum_div,Finset.sum_div]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by ring)
    (Finset.sum_congr rfl fun _ _ => by ring)

theorem expToBits (a : ℝ) : Real.exp a = (2:ℝ)^(a / Real.log 2) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    mul_div_cancel₀ _ (ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2)))]

theorem markedRowBits (f f₀ : FinitePlace F → ℝ) (r a₀ : InfinitePlace F → ℝ)
    (J : ℕ) {U V H H₀ D : ℝ} (hU : 0 ≤ U) (hD : 1 ≤ D)
    (hf : ∀ v, 0 ≤ f v) (hr : ∀ v, 0 ≤ r v)
    (hf₀ : ∀ v, 0 ≤ f₀ v) (ha₀ : ∀ v, 0 ≤ a₀ v)
    (hc : ∀ s, coefficientCost s f r ≤ H) (hc₀ : ∀ s, coefficientCost s f₀ a₀ ≤ H₀) :
    let b := fun v : FinitePlace F =>
      (f v + (U*f₀ v + Real.log ((v (J.factorial : F))⁻¹))) / Real.log 2
    let aa := fun v : InfinitePlace F =>
      (r v + (U*a₀ v + J * Real.log (max 1 V)) + Real.log D) / Real.log 2
    (∀ v, 0 ≤ b v) ∧ (∀ v, 0 ≤ aa v) ∧
    (∀ v : FinitePlace F, Real.exp (f v) * (Real.exp (U*f₀ v) * (v (J.factorial : F))⁻¹) ≤ (2:ℝ)^b v) ∧
    (∀ v, D * (Real.exp (r v) * (Real.exp (U*a₀ v) * (max 1 V)^J)) ≤ (2:ℝ)^aa v) ∧
    ∀ s, coefficientCost s b aa ≤
      (H + (U * H₀ + Real.log (J.factorial : ℝ) + J * Real.log (max 1 V)) + Real.log D) / Real.log 2 := by
  intro b aa
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hV : 1 ≤ max 1 V := le_max_left _ _
  refine ⟨fun v => div_nonneg (add_nonneg (hf v) (add_nonneg (mul_nonneg hU (hf₀ v))
    (integerLog_nonneg J.factorial v))) hl.le,
    fun v => div_nonneg (add_nonneg (add_nonneg (hr v) (add_nonneg (mul_nonneg hU (ha₀ v))
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hV)))) (Real.log_nonneg hD)) hl.le,?_,?_,?_⟩
  · intro v
    have hp : 0 < v (J.factorial : F) := v.val.pos (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    unfold b
    rw [← expToBits,Real.exp_add,Real.exp_add,Real.exp_log (inv_pos.mpr hp)]
  · intro v
    unfold aa
    rw [← expToBits,Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_nat_mul,
      Real.exp_log (zero_lt_one.trans_le hV),Real.exp_log (zero_lt_one.trans_le hD),mul_comm D]
  · intro s
    let g := fun v : FinitePlace F => U*f₀ v + Real.log ((v (J.factorial : F))⁻¹)
    let t := fun v : InfinitePlace F => U*a₀ v + J * Real.log (max 1 V)
    have he : coefficientCost s b aa =
        (coefficientCost s f r + coefficientCost s g t + Real.log D) / Real.log 2 := by
      have e := costToBits s (fun v => f v + g v + 0) (fun v => r v + t v + Real.log D)
      simp only [add_zero] at e
      rw [e,← coefficientCost_add]
      congr 1
      have hd : coefficientCost s (fun _ => 0) (fun _ => Real.log D) = Real.log D := by
        simp only [coefficientCost,zero_div,Finset.sum_const_zero,zero_add,← Finset.sum_mul,
          infinite_weight_normalized,one_mul]
      have hsum := coefficientCost_add s (fun v => f v + g v) (fun _ => 0)
        (fun v => r v + t v) (fun _ => Real.log D)
      simpa only [add_zero,hd] using hsum
    rw [he]
    refine div_le_div_of_nonneg_right (add_le_add (add_le_add (hc s) ?_) le_rfl) hl.le
    exact (trueTorusCost s f₀ a₀ J U V).trans
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hc₀ s) hU) le_rfl) le_rfl)

#print axioms markedRowBits
end Q484.Mixed

