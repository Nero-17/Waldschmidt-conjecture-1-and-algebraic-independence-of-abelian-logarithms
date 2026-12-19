import Q484.MixedFull.ProductJetEnvelope
import Q484.MixedFull.TrimEnvelope

namespace Q484.Mixed
open Q484.Local Q484.Smooth MvPolynomial
open scoped Classical
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {F V G Ω : Type} [Field F] [Fintype V] {d : ℕ}

theorem productCoeffArch (σ : F →+* ℂ) (P Q : MvPolynomial V F) {D : ℕ} {A B : ℝ}
    (hp : P.totalDegree ≤ D)
    (hP : ∀ m, ‖σ (P.coeff m)‖ ≤ A) (hQ : ∀ m, ‖σ (Q.coeff m)‖ ≤ B) (m : V →₀ ℕ) :
    ‖σ ((P * Q).coeff m)‖ ≤ ((D : ℝ)+1)^Fintype.card V * (A*B) := by
  have hA := (norm_nonneg _).trans (hP 0)
  have hB := (norm_nonneg _).trans (hQ 0)
  conv_lhs => rw [MvPolynomial.as_sum P, Finset.sum_mul, coeff_sum, map_sum]
  refine (norm_sum_le _ _).trans ?_
  have hc : (P.support.card : ℝ) ≤ ((D : ℝ)+1)^Fintype.card V := by
    exact_mod_cast Q484.Tensor.joint_support_card P hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (mul_nonneg hA hB))
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [coeff_monomial_mul']
  split
  · rw [map_mul, norm_mul]
    exact mul_le_mul (hP n) (hQ _) (norm_nonneg _) hA
  · rw [map_zero,norm_zero]
    exact mul_nonneg hA hB

theorem jetConvolutionArch (σ : F →+* ℂ) (P Q : (Fin d → ℕ) → MvPolynomial V F)
    {J D : ℕ} {A B : ℝ} (hp : ∀ i, (∑ t, i t) ≤ J → (P i).totalDegree ≤ D)
    (hP : ∀ i, (∑ t, i t) ≤ J → ∀ m, ‖σ ((P i).coeff m)‖ ≤ A)
    (hQ : ∀ i, (∑ t, i t) ≤ J → ∀ m, ‖σ ((Q i).coeff m)‖ ≤ B)
    (k : Fin d → ℕ) (hk : (∑ t, k t) ≤ J) (m : V →₀ ℕ) :
    ‖σ ((jetConvolution P Q k).coeff m)‖ ≤ (Fintype.card (JetIndex d (J+1)) : ℝ) *
      (((D : ℝ)+1)^Fintype.card V * (A*B)) := by
  have hA := (norm_nonneg _).trans (hP k hk 0)
  have hB := (norm_nonneg _).trans (hQ k hk 0)
  have small (i : Fin d → ℕ) (hi : i ≤ k) : (∑ t, i t) ≤ J :=
    (Finset.sum_le_sum (fun t _ => hi t)).trans hk
  let f : ↥(Finset.Iic k) → JetIndex d (J+1) := fun i =>
    ⟨i.val,Nat.lt_succ_of_le (small _ (Finset.mem_Iic.mp i.property))⟩
  have hc : ((Finset.Iic k).card : ℝ) ≤ Fintype.card (JetIndex d (J+1)) := by
    have h := Fintype.card_le_of_injective f
      (fun a b hab => Subtype.ext (congrArg (fun z : JetIndex d (J+1) => z.val) hab))
    rw [Fintype.card_coe] at h
    exact_mod_cast h
  rw [jetConvolution,coeff_sum,map_sum]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity)))
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i hi => ?_
  have hs := small (k-i) (fun t => Nat.sub_le _ _)
  exact productCoeffArch σ _ _ (hp _ hs) (hP _ hs) (hQ i (small i (Finset.mem_Iic.mp hi))) m

variable [DecidableEq G] {J D : ℕ} {A B : ℝ}

theorem productJetArch (σ : F →+* ℂ) (P Q : G → (Fin d → ℕ) → MvPolynomial V F)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : ∀ y k, (∑ t, k t) ≤ J → (P y k).totalDegree ≤ D)
    (hP : ∀ y k, (∑ t, k t) ≤ J → ∀ m, ‖σ ((P y k).coeff m)‖ ≤ A)
    (hQ : ∀ y k, (∑ t, k t) ≤ J → ∀ m, ‖σ ((Q y k).coeff m)‖ ≤ B)
    (i j : JetIndex d J × G) (m : V →₀ ℕ) :
    ‖σ ((productJet J (fun y => jetConvolution (P y) (Q y)) i j).coeff m)‖ ≤
      (Fintype.card (JetIndex d (J+1)) : ℝ) * (((D : ℝ)+1)^Fintype.card V * (A*B)) := by
  simp only [productJet, Q484.Arch.shiftedJet, Matrix.of_apply, globalJetOrder, Equiv.coe_fn_mk]
  split
  · refine jetConvolutionArch σ _ _ (hp j.2) (hP j.2) (hQ j.2) _ ?_ m
    exact (Finset.sum_le_sum (fun t _ => Nat.sub_le (i.1.val t) (j.1.val t))).trans
      i.1.property.le
  · have hz : (0 : MvPolynomial V F).coeff m = 0 := by simp
    rw [hz,map_zero,norm_zero]
    positivity

theorem productJetTrimArch [Fintype G] {R : ℝ}
    (P Q : Ω → G → (Fin d → ℕ) → MvPolynomial V F)
    (trim : Matrix (JetIndex d J × G) (JetIndex d J × G) F)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : ∀ u y k, (∑ t, k t) ≤ J → (P u y k).totalDegree ≤ D)
    (hP : ∀ u (σ : F →+* ℂ) y k, (∑ t, k t) ≤ J → ∀ m, ‖σ ((P u y k).coeff m)‖ ≤ A)
    (hQ : ∀ u (σ : F →+* ℂ) y k, (∑ t, k t) ≤ J → ∀ m, ‖σ ((Q u y k).coeff m)‖ ≤ B)
    (htrim : ∀ (σ : F →+* ℂ) k j, ‖σ (trim k j)‖ ≤ R)
    (u : Ω) (σ : F →+* ℂ) (i j : JetIndex d J × G) (m : V →₀ ℕ) :
    let raw := fun u => productJet J (fun y => jetConvolution (P u y) (Q u y))
    ‖σ (((raw u * trim.map (C : F →+* MvPolynomial V F)) i j).coeff m)‖ ≤
      (Fintype.card (JetIndex d J × G) : ℝ) *
        ((Fintype.card (JetIndex d (J+1)) : ℝ) * (((D : ℝ)+1)^Fintype.card V * (A*B)) * R) := by
  intro raw
  exact trimArch raw trim (fun u σ => productJetArch σ (P u) (Q u) hA hB
    (hp u) (hP u σ) (hQ u σ)) htrim u σ i j m

end Q484.Mixed
