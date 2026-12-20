import Q484.SignedFull.DirectFinalJetManyWeightedDegree
import Q484.HeightFull.ChosenSignedCorrectedDegree
import Q484.HeightFull.ChosenSignedSliceDegree

namespace Q484.HeightGrid
open Q484.JointCrystal Q484.Crystal Q484.CrystalFull Q484.Signed.Direct Q484.Tensor
open Q484.Mixed Q484.Local Q484.Readout Q484.PositiveSection Q484.Smooth MvPolynomial

variable {ι I J₀ S F E Λ Y Z W T : Type} [Field F] [Field E]

theorem chosen_signed_unrename_degree (u₀ : S) (P : MvPolynomial (FinalParam I J₀ S) F) :
    P.totalDegree ≤ (rename signedSlot P).totalDegree := by
  let back : SignedSlot I J₀ S → FinalParam I J₀ S := Sum.elim Sum.inl (fun a =>
    match a with
    | some (some s, ij) => .inr (s, ij)
    | _ => .inr (u₀, 0, 0))
  have h : (rename back).comp (rename signedSlot) = AlgHom.id F _ := by
    ext i
    rcases i with i | ⟨s, ij⟩ <;> simp [signedSlot, back]
  have hh := totalDegree_rename_le back (rename signedSlot P)
  rw [show rename back (rename signedSlot P) = P from DFunLike.congr_fun h P] at hh
  exact hh

variable [NumberField F] [Fintype (Col I J₀)] [DecidableEq (Col I J₀)] {n : ℕ}
    [Fintype ι] [Fintype I] [Fintype J₀] [Fintype S] [DecidableEq Y] [Fintype Y]

set_option maxHeartbeats 2500000 in
theorem chosen_signed_weighted_degree (σ : F →+* E) (w shift : ℕ)
    (curve : I → S) (u₀ : S) (n₀ : ℕ) (row col : J₀ → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J₀ S) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)
    (z : Y → ι × Fin 3 → F) (s : Z → Finset Λ) (f : Z → Λ → MvPolynomial (ι × Fin 3) F)
    (scalar : Y → F) (power : Z → Λ → ℕ) (expo : Z → Λ → J₀ → ℤ) (tor : Y → J₀ → Fˣ)
    (factor : Z → Λ → MvPolynomial (FinalParam I J₀ S) F)
    {J d degFactor len : ℕ} {H : Z → Λ → ℝ} {G : ℝ}
    (hd : ∀ r l, l ∈ s r → (f r l).totalDegree ≤ d) (hχ : ∀ i, (χ i).totalDegree ≤ 1)
    (hq : ∀ i, (q₀ i).totalDegree ≤ 1)
    (hf : ∀ r l, l ∈ s r → jointEnvelope (K := F) (fun a => ∃ m,
      (rename (Sum.inl (β := FinalParam I J₀ S)) (f r l)).coeff m = a) (H r l))
    (hw : jointEnvelope (K := F) (fun a => ∃ i j m,
      (finalJetField curve u₀ n₀ row col χ q₀ label e c i j).coeff m = a) G)
    (hfactor : ∀ r l, l ∈ s r → (factor r l).totalDegree ≤ degFactor)
    (right : Matrix (JetIndex n J × Y) (JetIndex n J × Y) F)
    (lift : Z → Matrix (JetIndex n J × Y) (JetIndex n J × Y) F)
    (words : W → List Z) (out : Matrix T (JetIndex n J × Y) F)
    (input : Matrix (JetIndex n J × Y) T F) (hlen : ∀ t, (words t).length ≤ len)
    (i : W × T) (j : T) :
    let pol := fun r => Matrix.of fun a b => finalJetTranslate shift (∑ l ∈ s r,
      factor r l * productJet J (fun t =>
        jetConvolution (finalJetPolynomial curve u₀ n₀ row col χ q₀ label e c (z t) (f r l))
          (finalJetExtra e (scalar t) (power r l)
            (finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ e (expo r l) (tor t)))) a b)
    let op := fun r => pol r * right.map (C : F →+* MvPolynomial (FinalParam I J₀ S) F) +
      (lift r).map (C : F →+* MvPolynomial (FinalParam I J₀ S) F)
    (MvPolynomial.map σ (sliceMatrix (fun r => (op r).map (rename signedSlot)) words
      (manyScalarPolynomial F S (SignedSlot I J₀ S) w Sum.inr • out.map C) (input.map C) i j)).totalDegree ≤
      1 + 2*w + len*(d + 5*J + degFactor) := by
  intro pol op
  refine chosen_signed_slice_degree_map σ w op words out input ?_ hlen i j
  intro r
  refine chosen_signed_corrected_degree (pol r) right (lift r) ?_
  intro a b
  refine (chosen_signed_unrename_degree u₀ _).trans ?_
  exact finalJetManyWeighted_degree curve u₀ n₀ row col χ q₀ label e c z (s r) (f r)
    scalar (power r) (expo r) tor (factor r) shift J (hd r) hχ hq (hf r) hw (hfactor r) a b

#print axioms chosen_signed_weighted_degree
end Q484.HeightGrid

