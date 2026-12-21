import Q484.MixedFull.MarkedTorusRaw
import Q484.MixedFull.MarkedTorusEnvelope
import Q484.MixedFull.JetConvolutionEnvelope
import Q484.MixedFull.TorusJetWeightHeight

namespace Q484.Mixed
open MvPolynomial Q484.Local Q484.Smooth Q484.HeightGrid
open scoped Classical
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
variable {F I T Ω G : Type} [Field F] [Fintype I] [Fintype T] {d J D : ℕ}

theorem markedTorusCut_degree (j N : ℕ) (ζ : T → Fˣ) (a : T → ℤ) (t : Fin d)
    (cut : ℕ) (k : Fin d → ℕ) :
    (if k t ≤ cut then markedTorusPolynomial I j N ζ a t k cut else 0).totalDegree ≤ cut := by
  split
  · next ht =>
      unfold markedTorusPolynomial
      split
      · rw [markedTorusLinear_layer]
        refine (totalDegree_mul _ _).trans ?_
        have h := jetCut_degree (characterLayer I j N ζ a) (cut - k t) 0
          (fun h _ => characterLayer_degree j N ζ a h)
        exact (Nat.add_le_add h (characterLayer_degree 1 1 (1 : T → Fˣ) a (k t))).trans
          (by omega)
      · simp
  · simp

private theorem weightProductDegree {V : Type} (W : Fin d → MvPolynomial V F)
    (k : Fin d → ℕ) (hk : (∑ i, k i) ≤ J) (hw : ∀ i, (W i).totalDegree ≤ D) :
    (∏ i, (W i ^ k i * C (((k i).factorial : F)⁻¹))).totalDegree ≤ J * D := by
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (Nat.mul_le_mul_right D hk))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, add_zero]
  exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hw i))

theorem correctedTorusJet_degree (j N : ℕ) (ζ : T → Fˣ) (a : T → ℤ) (t : Fin d)
    (W : Fin d → MvPolynomial (I ⊕ T) F) (cut : ℕ) (k : Fin d → ℕ)
    (hk : (∑ i, k i) ≤ J) (hw : ∀ i, (W i).totalDegree ≤ D) :
    (correctedTorusJet I j N ζ a t W cut k).totalDegree ≤ cut + J * D := by
  unfold correctedTorusJet
  apply jetConvolution_degree
  · exact fun i _ => markedTorusCut_degree j N ζ a t cut i
  · exact fun i hi => weightProductDegree W i
      ((Finset.sum_le_sum (fun l _ => hi l)).trans hk) hw

theorem correctedTorusJetEnvelope [NumberField F]
    (J cut N D : ℕ) (A H : ℝ) (row : G → ℕ) (ζ : G → T → Fˣ) (χ : Ω → T → ℤ)
    (t : Fin d) (W : Ω → G → Fin d → MvPolynomial (I ⊕ T) F)
    (hN : 0 < N) (hrow : ∀ y, row y ≤ N) (hζ : ∀ y i, (ζ y i : F) ^ N = 1)
    (hχ : ∀ u, (∑ i, |(χ u i : ℝ)|) ≤ A)
    (hw : ∀ u y i, (W u y i).totalDegree ≤ D)
    (hW : jointEnvelope (K := F) (fun z => ∃ u y i m, (W u y i).coeff m = z) H) :
    jointEnvelope (K := F) (fun z => ∃ u y, ∃ k : Fin d → ℕ, (∑ i, k i) ≤ J ∧
      ∃ m, (correctedTorusJet I (row y) N (ζ y) (χ u) t (W u y) cut k).coeff m = z)
      ((Real.log ((N ^ cut * cut.factorial : ℕ) : ℝ) + cut * Real.log (max 1 A)) +
        (Real.log (J.factorial : ℝ) + J * Real.log (max 1 A)) +
        Real.log (((Fintype.card (Fin (cut+1)) : ℝ) + 1) *
          ((cut : ℝ) + 1) ^ Fintype.card (I ⊕ T)) +
        (J * (H + Real.log (2 * ((D : ℝ) + 1) ^ Fintype.card (I ⊕ T))) + Real.log (J.factorial : ℝ)) +
        Real.log (((Fintype.card (JetIndex d (J+1)) : ℝ) + 1) *
          ((cut : ℝ) + 1) ^ Fintype.card (I ⊕ T))) := by
  let P := fun u y (k : Fin d → ℕ) => if k t ≤ cut then
    markedTorusPolynomial I (row y) N (ζ y) (χ u) t k cut else 0
  let Q := fun u y (k : Fin d → ℕ) =>
    ∏ i, (W u y i ^ k i * C (((k i).factorial : F)⁻¹))
  refine jetConvolutionEnvelope (J := J) P Q cut (J*D) _ _
    (fun u y k _ => markedTorusCut_degree _ _ _ _ _ _ _)
    (fun u y k hk => weightProductDegree _ k hk (hw u y)) ?_
    (torusJetWeight_joint W J D H hw hW)
  apply jointWithZero (markedTorusPolynomialEnvelope (I := I) J cut N A row ζ χ t hN hrow hζ hχ)
  rintro _ ⟨u,y,k,hk,m,rfl⟩
  unfold P
  split
  · exact Or.inr ⟨u,y,k,hk,m,rfl⟩
  · simp

end Q484.Mixed
