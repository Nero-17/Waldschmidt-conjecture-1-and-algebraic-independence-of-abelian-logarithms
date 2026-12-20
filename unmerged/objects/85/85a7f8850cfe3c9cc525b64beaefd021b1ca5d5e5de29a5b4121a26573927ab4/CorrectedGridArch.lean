import Q484.MixedFull.WeightProductArch
import Q484.MixedFull.CorrectedTorusEnvelope
import Q484.MixedFull.MarkedWeightArch
namespace Q484.Mixed
open MvPolynomial Q484.Main Q484.Smooth Q484.HeightGrid
open scoped Classical
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {I T F : Type} [Fintype I] [Fintype T] [Field F] [NumberField F] {d : ℕ}

theorem markedCutArch (σ : F →+* ℂ) (j N : ℕ) (ζ : T → Fˣ) (a : T → ℤ)
    (t : Fin d) (cut : ℕ) (A : ℝ) (hN : 0 < N) (hj : j ≤ N)
    (hζ : ∀ i, (ζ i : F)^N = 1) (ha : (∑ i, |(a i : ℝ)|) ≤ A)
    (k : Fin d → ℕ) (m : (I ⊕ T) →₀ ℕ) :
    ‖σ ((if k t ≤ cut then markedTorusPolynomial I j N ζ a t k cut else 0).coeff m)‖ ≤
      ((cut : ℝ)+1)^Fintype.card (I ⊕ T) * (((cut : ℝ)+1) * (max 1 A)^cut) := by
  have hB : 1 ≤ max (1 : ℝ) A := le_max_left _ _
  have hA : (∑ i, |(a i : ℝ)|) ≤ max 1 A := ha.trans (le_max_right _ _)
  have h0 : 0 ≤ (∑ i, |(a i : ℝ)|) := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hpos : 0 < max (1 : ℝ) A := zero_lt_one.trans_le hB
  split
  case isFalse => simp <;> positivity
  next ht =>
    unfold markedTorusPolynomial
    split
    case isFalse => simp <;> positivity
    rw [markedTorusLinear_layer, jetCut, Finset.sum_mul, coeff_sum, map_sum]
    refine (norm_sum_le _ _).trans ?_
    let b := ((cut : ℝ)+1)^Fintype.card (I ⊕ T) * (max 1 A)^cut
    have bound (h : ℕ) (hh : h ∈ Finset.range (cut - k t + 1)) :
        ‖σ ((characterLayer I j N ζ a h *
          characterLayer I 1 1 (1 : T → Fˣ) a (k t)).coeff m)‖ ≤ b := by
      have hh' := Finset.mem_range.mp hh
      refine (productCoeffArch σ _ _ ((characterLayer_degree j N ζ a h).trans
        (show h ≤ cut by omega))
        (characterLayer_arch σ hN hj ζ hζ a h)
        (characterLayer_arch σ (N := 1) (j := 1) (by decide) le_rfl
          (1 : T → Fˣ) (by simp) a (k t)) m).trans ?_
      unfold b
      rw [← pow_add]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ h0 hA _).trans
        (pow_le_pow_right₀ hB (by omega))) (by positivity)
    refine (Finset.sum_le_sum bound).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsize : (↑(cut - k t + 1) : ℝ) ≤ (cut : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (Nat.sub_le cut (k t)) 1
    change (↑(cut - k t + 1) : ℝ) * (((cut : ℝ)+1)^Fintype.card (I ⊕ T) * (max 1 A)^cut) ≤ _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsize (by positivity)) (by positivity)

theorem correctedGridArch [DecidableEq I] [DecidableEq T]
    (σ : F →+* ℂ) (e : Fin d ≃ Letter (I ⊕ T)) (j N : ℕ) (ζ : T → Fˣ) (a : T → ℤ)
    (t : Fin d) (cut J : ℕ) (A : ℝ) (hN : 0 < N) (hj : j ≤ N)
    (hζ : ∀ i, (ζ i : F)^N = 1) (ha : (∑ i, |(a i : ℝ)|) ≤ A)
    (k : Fin d → ℕ) (hk : (∑ i, k i) ≤ J) (m : (I ⊕ T) →₀ ℕ) :
    ‖σ ((correctedTorusJet I j N ζ a t
      (markedWeight I a t (fun i => (gridWeight e a i : F))) cut k).coeff m)‖ ≤
      (Fintype.card (JetIndex d (J+1)) : ℝ) *
      (((cut : ℝ)+1)^Fintype.card (I ⊕ T) *
        ((((cut : ℝ)+1)^Fintype.card (I ⊕ T) * (((cut : ℝ)+1) * (max 1 A)^cut)) *
          (2 ^ Fintype.card (I ⊕ T) * max 1 A)^J)) := by
  unfold correctedTorusJet
  refine jetConvolutionArch σ _ _ (fun i _ => markedTorusCut_degree j N ζ a t cut i)
    (fun i _ => markedCutArch σ j N ζ a t cut A hN hj hζ ha i) ?_ k hk m
  intro i hi
  exact weightProductArch σ _ (le_max_left _ _) (markedWeight_degree a t _)
    (markedWeightArch σ a t (gridWeight e a) ha (fun r => (gridWeightAbs e a r).trans ha)) J i hi

#print axioms correctedGridArch
end Q484.Mixed




