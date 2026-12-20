import Q484.HeightFull.ChosenSignedWeightedDegree
import Q484.SignedFull.DirectFinalJetPsiDegree
import Q484.SignedFull.DirectFinalJetPsiEval
namespace Q484.Signed.Direct
open Q484.Smooth Q484.Arch Q484.Crystal Q484.HeightGrid Q484.Mixed Q484.Local Q484.JointCrystal MvPolynomial
open Q484.Tensor
open scoped Classical
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {ι I J₀ C₀ F Y W V Z : Type} [Field F] [NumberField F] [Fintype (Col I J₀)] [DecidableEq (Col I J₀)]
    [Fintype ι] [Fintype I] [Fintype J₀] [Fintype C₀] [DecidableEq Y] [Fintype Y] {n : ℕ}

theorem finalJetManyPsi_fixed_degree {E : Type} [Field E] (σ : F →+* E) (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ)
    (row col : J₀ → I) (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)
    (z : Y → ι × Fin 3 → F) (Ψ : Z → MvPolynomial (MarkIndex I J₀ ⊕ (ι × Fin 3) ⊕ Unit ⊕ (J₀ × Bool)) F)
    (f : Z → ((MarkIndex I J₀ ⊕ (ι × Fin 3) ⊕ Unit ⊕ (J₀ × Bool)) →₀ ℕ) → MvPolynomial (ι × Fin 3) F)
    (scalar : Y → F) (tor : Y → J₀ → Fˣ)
    (shift J D H k : ℕ)
    (hdeg : ∀ u, (Ψ u).totalDegree ≤ D)
    (hd : ∀ u l, l ∈ (Ψ u).support → (f u l).totalDegree ≤ D + H*k)
    (hχ : ∀ i, (χ i).totalDegree ≤ 1) (hq : ∀ i, (q₀ i).totalDegree ≤ 1)
    {bound : Z → ((MarkIndex I J₀ ⊕ (ι × Fin 3) ⊕ Unit ⊕ (J₀ × Bool)) →₀ ℕ) → ℝ} {G : ℝ}
    (hf : ∀ u l, l ∈ (Ψ u).support → jointEnvelope (K := F) (fun a => ∃ m,
      (rename (Sum.inl (β := FinalParam I J₀ C₀)) (f u l)).coeff m = a) (bound u l))
    (hw : jointEnvelope (K := F) (fun a => ∃ i j m,
      (finalJetField curve u₀ n₀ row col χ q₀ label e c i j).coeff m = a) G)
    (w len : ℕ) (B₁ : Z → Matrix (JetIndex n J × Y) (JetIndex n J × Y) F) (right : Matrix (JetIndex n J × Y) (JetIndex n J × Y) F)
    (lift : Z → Matrix (JetIndex n J × Y) (JetIndex n J × Y) F) (words : W → List Z)
    (out : Matrix V (JetIndex n J × Y) F) (input : Matrix (JetIndex n J × Y) V F)
    (hlen : ∀ t, (words t).length ≤ len) (l : W × V) (j : V) :
    let s := fun u => (Ψ u).support
    let power := fun _ : Z => @finalJetPsiScalar (MarkIndex I J₀) (ι × Fin 3) J₀
    let expo := fun _ : Z => @finalJetPsiWeight (MarkIndex I J₀) (ι × Fin 3) J₀
    let factor := fun (_ : Z) (l : (MarkIndex I J₀ ⊕ (ι × Fin 3) ⊕ Unit ⊕ (J₀ × Bool)) →₀ ℕ) =>
      rename (Sum.inl : MarkIndex I J₀ → FinalParam I J₀ C₀) (monomial (finalJetPsiMark l) (1:F))
    let P := fun u => Matrix.of fun a b : JetIndex n J × Y =>
      finalJetTranslate shift (∑ l ∈ s u, factor u l * productJet J (fun y =>
        jetConvolution (finalJetPolynomial curve u₀ n₀ row col χ q₀ label e c (z y) (f u l))
          (finalJetExtra e (scalar y) (power u l) (finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ e (expo u l) (tor y)))) a b)
    let ops := fun u => (P u * (B₁ u).map (C : F →+* MvPolynomial (FinalParam I J₀ C₀) F) * right.map (C : F →+* MvPolynomial (FinalParam I J₀ C₀) F) +
      (lift u).map (C : F →+* MvPolynomial (FinalParam I J₀ C₀) F)).map (rename signedSlot)
    (MvPolynomial.map σ (sliceMatrix ops words
      (manyScalarPolynomial F C₀ (SignedSlot I J₀ C₀) w Sum.inr • out.map C) (input.map C) l j)).totalDegree ≤
      1 + 2*w + len*(D + H*k + 5*J + D) := by
  intro s power expo factor P ops
  refine chosen_signed_slice_degree_map σ w
    (fun u => P u * (B₁ u).map (C : F →+* MvPolynomial (FinalParam I J₀ C₀) F) *
      right.map (C : F →+* MvPolynomial (FinalParam I J₀ C₀) F) +
      (lift u).map (C : F →+* MvPolynomial (FinalParam I J₀ C₀) F)) words out input ?_ hlen l j
  intro u
  refine chosen_signed_corrected_degree _ right (lift u) ?_
  intro a b
  rw [Matrix.mul_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun t _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [Matrix.map_apply,totalDegree_C,add_zero]
  refine (chosen_signed_unrename_degree u₀ (P u a t)).trans ?_
  refine finalJetManyWeighted_degree curve u₀ n₀ row col χ q₀ label e c z (s u) (f u)
    scalar (power u) (expo u) tor (factor u) shift J (hd u) hχ hq (hf u) hw ?_ a t
  intro m hm
  exact (totalDegree_rename_le _ _).trans (finalJetPsi_degree (Ψ u) (hdeg u) m hm).1

#print axioms finalJetManyPsi_fixed_degree
end Q484.Signed.Direct
