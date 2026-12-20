import Q484.QuantFull.CorrectedJoint

namespace Q484.QuantTheta
open Q484.Mixed MvPolynomial Q484.Smooth
open scoped Classical
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

variable {F V G Ω : Type} [Field F] [Fintype V] {d J D : ℕ}

private theorem convolveArch (σ : F →+* ℂ)
    (P Q : (Fin d → ℕ) → MvPolynomial V F) {A B : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hp : ∀ j, (∑ i, j i) ≤ J → (P j).totalDegree ≤ D)
    (hP : ∀ j, (∑ i, j i) ≤ J → ∀ m, ‖σ ((P j).coeff m)‖ ≤ A)
    (hQ : ∀ j, (∑ i, j i) ≤ J → ∀ m, ‖σ ((Q j).coeff m)‖ ≤ B)
    (j : Fin d → ℕ) (hj : (∑ i, j i) ≤ J) (m : V →₀ ℕ) :
    ‖σ ((jetConvolution P Q j).coeff m)‖ ≤
      (Fintype.card (JetIndex d (J+1)) : ℝ) * (((D:ℝ)+1)^Fintype.card V * (A*B)) := by
  have small (i : Fin d → ℕ) (hi : i ∈ Finset.Iic j) : (∑ a, i a) ≤ J :=
    (Finset.sum_le_sum (fun a _ => Finset.mem_Iic.mp hi a)).trans hj
  have hc : (Finset.Iic j).card ≤ Fintype.card (JetIndex d (J+1)) := by
    let f : ↥(Finset.Iic j) → JetIndex d (J+1) :=
      fun i => ⟨i.val,Nat.lt_succ_of_le (small i.val i.property)⟩
    simpa using Fintype.card_le_of_injective f
      (fun i l h => Subtype.ext (congrArg (fun t : JetIndex d (J+1) => t.val) h))
  rw [jetConvolution, coeff_sum, map_sum]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hc : ((Finset.Iic j).card : ℝ) ≤ _) (by positivity)))
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i hi => ?_
  have hs : (∑ a, (j-i) a) ≤ J :=
    (Finset.sum_le_sum (fun a _ => Nat.sub_le (j a) (i a))).trans hj
  have hcard : ((P (j-i)).support.card : ℝ) ≤ ((D:ℝ)+1)^Fintype.card V := by
    exact_mod_cast Q484.Tensor.joint_support_card (P (j-i)) (hp _ hs)
  conv_lhs => rw [MvPolynomial.as_sum (P (j-i)), Finset.sum_mul, coeff_sum, map_sum]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hcard (by positivity)))
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [coeff_monomial_mul']
  split
  · rw [map_mul,norm_mul]
    exact mul_le_mul (hP _ hs n) (hQ i (small i hi) _) (norm_nonneg _) ha
  · rw [map_zero,norm_zero]
    exact mul_nonneg ha hb

theorem correctedArch [Fintype G] [DecidableEq G]
    (P Q : Ω → G → (Fin d → ℕ) → MvPolynomial V F)
    (trim : Matrix (JetIndex d J × G) (JetIndex d J × G) F)
    {A B C₀ limit : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hp : ∀ u y j, (∑ i, j i) ≤ J → (P u y j).totalDegree ≤ D)
    (hP : ∀ u y (σ : F →+* ℂ) j, (∑ i, j i) ≤ J → ∀ m, ‖σ ((P u y j).coeff m)‖ ≤ A)
    (hQ : ∀ u y (σ : F →+* ℂ) j, (∑ i, j i) ≤ J → ∀ m, ‖σ ((Q u y j).coeff m)‖ ≤ B)
    (ht : ∀ (σ : F →+* ℂ) i j, ‖σ (trim i j)‖ ≤ C₀)
    (hlim : (Fintype.card (JetIndex d J × G) : ℝ) *
      ((Fintype.card (JetIndex d (J+1)) : ℝ) * (((D:ℝ)+1)^Fintype.card V * (A*B)) * C₀) ≤
      (2:ℝ)^limit) :
    let Y := JetIndex d J × G
    let raw := fun u => productJet J (fun y => jetConvolution (P u y) (Q u y))
    ∀ u (σ : F →+* ℂ) i j m,
      ‖σ (((raw u * trim.map (C : F →+* MvPolynomial V F) :
        Matrix Y Y (MvPolynomial V F)) i j).coeff m)‖ ≤ (2:ℝ)^limit := by
  intro Y raw u σ i j m
  refine le_trans (trimArch raw trim ?_ ht u σ i j m) hlim
  intro w τ a b n
  simp only [raw, productJet, Q484.Arch.shiftedJet, Matrix.of_apply, globalJetOrder, Equiv.coe_fn_mk]
  split
  · apply convolveArch τ _ _ ha hb (hp w b.2) (hP w b.2 τ) (hQ w b.2 τ)
    exact (Finset.sum_le_sum (fun t _ => Nat.sub_le (a.1.val t) (b.1.val t))).trans
      (Nat.le_of_lt a.1.property)
  · simp
    positivity

#print axioms correctedArch
end Q484.QuantTheta
