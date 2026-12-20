import Q484.ChartPhysical.MixedSourcePhase

namespace Q484.ChartPhysical
open Q484.Mixed Q484.Readout Q484.Main Q484.PositiveSection Q484.QuantTheta Q484.CompareFull
open scoped Classical
set_option maxHeartbeats 2500000

private theorem sourceSumBound {I : Type} [Fintype I] (m : ℕ)
    (f : I → ℂ) (b : I → ℝ) (hf : ∀ i, ‖f i‖ ≤ b i * m) :
    ‖∑ i, f i‖ ≤ (∑ i, b i) * m := by
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => hf i))

local notation "ω" => (2 * Real.pi * Complex.I : ℂ)

theorem mixedSourcePhaseBound {n dim l : ℕ} {T : Type} [Fintype T] [DecidableEq T]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (basis : (Fin n → ℂ) ≃ₗ[ℂ] V) (U : V) (z : Fin n ⊕ T → ℂ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (m : ℕ) (w : BoundedFrequency l m),
      (∀ j i, ‖(sourceVectorFreq e ιe w j i : ℂ)‖ ≤ (m:ℝ)) ∧
      ‖sourceMarkCorrection e ιe basis U z w‖ ≤ L*m ∧
      ∀ y : Fin l → ℂ, ‖y‖ ≤ 2 →
        ‖Complex.exp (sourceTorusLinear ιe (sourceTorusFreq ιe w) z y) *
          Complex.exp (pureTorusPhase e ιe w y)‖ ≤ Real.exp (L*m) := by
  let A := ∑ i, ‖basis.symm U i‖
  let B := ∑ r : T, ‖z (.inr r)‖
  let D := ∑ _r : T, ‖ω‖ * 2
  let L₁ := ‖ω‖ + ‖ω‖ * A + B
  let L₂ := D + B * 2 + ∑ _j : Fin dim, D
  refine ⟨max 1 (max L₁ L₂), le_max_left _ _, ?_⟩
  intro m w
  have hw (i : Fin l) : ‖(w.val i : ℂ)‖ ≤ (m:ℝ) := by
    simp only [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast w.property i
  have hf (j i) : ‖(sourceVectorFreq e ιe w j i : ℂ)‖ ≤ (m:ℝ) := by
    rw [sourceVectorFreq, Int.cast_neg, norm_neg]
    exact hw _
  have ht (r) : ‖(sourceTorusFreq ιe w r : ℂ)‖ ≤ (m:ℝ) := by
    rw [sourceTorusFreq, Int.cast_neg, norm_neg]
    exact hw _
  have hz : ‖∑ r : T, (sourceTorusFreq ιe w r : ℂ) * z (.inr r)‖ ≤ B * m := by
    apply sourceSumBound m _ (fun r => ‖z (.inr r)‖)
    intro r
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (ht r) (norm_nonneg _)
  refine ⟨hf,?_,?_⟩
  · have hv : ‖∑ i, (sourceVectorFreq e ιe w none i : ℂ) * basis.symm U i‖ ≤ A * m := by
      apply sourceSumBound m _ (fun i => ‖basis.symm U i‖)
      intro i
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (hf none i) (norm_nonneg _)
    refine le_trans (b := L₁ * (m:ℝ)) ?_
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Nat.cast_nonneg _))
    unfold sourceMarkCorrection phase L₁
    rw [add_mul, add_mul, mul_assoc ‖ω‖ A]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) hz)
    · rw [norm_mul, norm_neg]
      exact mul_le_mul_of_nonneg_left (hw _) (norm_nonneg _)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)
  intro y hy
  have hy' (i) : ‖y i‖ ≤ 2 := (norm_le_pi_norm y i).trans hy
  have hgrid : ‖torusGridLinear ιe (sourceTorusFreq ιe w) y‖ ≤ D * m := by
    rw [torusGridLinear_apply]
    apply sourceSumBound m _ (fun _ => ‖ω‖ * 2)
    intro r
    rw [norm_mul, norm_mul, mul_comm ‖(sourceTorusFreq ιe w r : ℂ)‖, mul_right_comm ‖ω‖]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hy' _) (norm_nonneg _))
      (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left (ht r) (by positivity))
  have hpure : ‖pureTorusPhase e ιe w y‖ ≤ (∑ _j : Fin dim, D) * m := by
    apply sourceSumBound m _ (fun _ => D)
    intro j
    apply sourceSumBound m _ (fun _ => ‖ω‖ * 2)
    intro r
    rw [norm_mul, norm_mul, norm_neg, mul_right_comm ‖ω‖]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hy' _) (norm_nonneg _))
      (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left (hw _) (by positivity))
  rw [← Complex.exp_add, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  refine (Complex.re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  refine le_trans (b := L₂ * (m:ℝ)) ?_
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Nat.cast_nonneg _))
  unfold L₂
  rw [add_mul, add_mul, mul_right_comm B, sourceTorusLinear, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  refine add_le_add ((norm_add_le _ _).trans (add_le_add hgrid ?_)) hpure
  rw [norm_mul]
  exact mul_le_mul hz (hy' (ιe.symm (.inl ()))) (norm_nonneg _) ((norm_nonneg _).trans hz)

#print axioms mixedSourcePhaseBound
end Q484.ChartPhysical
