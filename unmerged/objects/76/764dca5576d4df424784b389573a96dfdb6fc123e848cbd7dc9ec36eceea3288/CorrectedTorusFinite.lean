import Q484.QuantFull.RowConvolution
import Q484.MixedFull.MarkedWeightHeight
import Q484.MixedFull.TorusJetWeightLocal
import Q484.MixedFull.MarkedTorusRaw

namespace Q484.Mixed
open MvPolynomial NumberField Q484.HeightGrid
open scoped Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {F I T : Type} [Field F] [NumberField F] [Fintype I] [Fintype T] {d J N : ℕ}

private theorem sumBound {ι : Type} (v : FinitePlace F) (s : Finset ι) (f : ι → F)
    {B : ℝ} (h : 0 ≤ B) (hf : ∀ i ∈ s, v (f i) ≤ B) : v (∑ i ∈ s, f i) ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (map_add_le_max v _ _).trans (max_le (hf i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))))

private theorem invNatBound (v : FinitePlace F) {a b : ℕ} (hb : b ≠ 0) (hd : a ∣ b) :
    (v (a : F))⁻¹ ≤ (v (b : F))⁻¹ := by
  apply inv_anti₀ (v.val.pos (Nat.cast_ne_zero.mpr hb))
  obtain ⟨k,hk⟩ := hd
  rw [hk,Nat.cast_mul,map_mul]
  exact mul_le_of_le_one_right (v.val.nonneg _)
    ((show IsNonarchimedean v from fun x y => map_add_le_max v x y).apply_natCast_le_one
      (by simp) (map_one v))

theorem markedWeight_finite (v : FinitePlace F) (a : T → ℤ) (t : Fin d) (w : Fin d → ℤ)
    (i : Fin d) (m : (I ⊕ T) →₀ ℕ) :
    v ((markedWeight I a t (fun j => (w j : F)) i).coeff m) ≤ 1 := by
  have he : markedTorusLinear I F a = characterLayer I 1 1 (1 : T → Fˣ) a 1 := by
    simpa using markedTorusLinear_layer (I := I) (F := F) a 1
  rw [markedWeight,coeff_sub,sub_eq_add_neg]
  refine (map_add_le_max v _ _).trans (max_le ?_ ?_)
  · rw [coeff_C]
    split
    · exact (show IsNonarchimedean v from fun x y => map_add_le_max v x y).apply_intCast_le_one
        (by simp) (map_one v) (fun x => v.val.map_neg x)
    · simp
  · change v.val (-_) ≤ 1
    rw [v.val.map_neg]
    change v _ ≤ 1
    split
    · rw [he]
      simpa using characterLayer_finite 1 (N := 1) (by decide) (1 : T → Fˣ) (by simp) a 1 m v
    · simp

theorem correctedTorusJet_finite (v : FinitePlace F) (j cut : ℕ) (hN : N ≠ 0)
    (ζ : T → Fˣ) (hζ : ∀ i, (ζ i : F) ^ N = 1) (a : T → ℤ) (t : Fin d) (w : Fin d → ℤ)
    (k : Fin d → ℕ) (hk : (∑ i, k i) ≤ J) (m : (I ⊕ T) →₀ ℕ) :
    v ((correctedTorusJet I j N ζ a t (markedWeight I a t (fun i => (w i : F))) cut k).coeff m) ≤
      (v ((N ^ cut * cut.factorial : ℕ) : F))⁻¹ * (v (J.factorial : F))⁻¹ * (v (J.factorial : F))⁻¹ := by
  have h₁ : 0 ≤ (v ((N ^ cut * cut.factorial : ℕ) : F))⁻¹ := inv_nonneg.mpr (v.val.nonneg _)
  have h₂ : 0 ≤ (v (J.factorial : F))⁻¹ := inv_nonneg.mpr (v.val.nonneg _)
  unfold correctedTorusJet
  refine Q484.QuantTheta.rowConvolutionFinite v _ _ ?_ ?_ k hk m
  · intro b hb z
    have ht : b t ≤ J := (Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ t)).trans hb
    split
    · unfold markedTorusPolynomial
      split
      · rw [markedTorusLinear_layer]
        conv_lhs => rw [MvPolynomial.as_sum (jetCut _ _),Finset.sum_mul,coeff_sum]
        refine sumBound v _ _ (mul_nonneg h₁ h₂) ?_
        intro c _
        rw [coeff_monomial_mul']
        split
        · rw [map_mul]
          refine mul_le_mul ?_ ?_ (v.val.nonneg _) h₁
          · rw [jetCut,coeff_sum]
            refine sumBound v _ _ h₁ ?_
            intro r hr
            have hr' : r ≤ cut := by simp only [Finset.mem_range] at hr; omega
            refine (characterLayer_finite j hN ζ hζ a r c v).trans ?_
            simpa only [Nat.cast_mul,Nat.cast_pow] using invNatBound v
              (mul_ne_zero (pow_ne_zero cut hN) (Nat.factorial_ne_zero cut))
              (mul_dvd_mul (pow_dvd_pow N hr') (Nat.factorial_dvd_factorial hr'))
          · refine (characterLayer_finite 1 (N := 1) (by decide) (1 : T → Fˣ)
              (by simp) a (b t) _ v).trans ?_
            simpa using invNatBound v (Nat.factorial_ne_zero J) (Nat.factorial_dvd_factorial ht)
        · rw [map_zero]; exact mul_nonneg h₁ h₂
      · rw [coeff_zero,map_zero]; exact mul_nonneg h₁ h₂
    · rw [coeff_zero,map_zero]; exact mul_nonneg h₁ h₂
  · intro b hb z
    rw [Finset.prod_mul_distrib, ← map_prod, mul_comm, coeff_C_mul, ← Finset.prod_inv_distrib,
      ← Nat.cast_prod, map_mul,map_inv₀]
    refine (mul_le_of_le_one_right (inv_nonneg.mpr (v.val.nonneg _)) ?_).trans
      (invNatBound v (Nat.factorial_ne_zero J)
        (dvd_trans (torus_weight_dvd b Finset.univ) (Nat.factorial_dvd_factorial hb)))
    simpa using torus_weight_finite v (markedWeight I a t (fun i => (w i : F))) b 0
      (fun i n => by rw [Real.exp_zero]; exact markedWeight_finite v a t w i n) z

end Q484.Mixed
