import Q484.HeightFull.ChosenSignedSliceDegree
import Q484.SignedFull.DirectFinalJetExtraDegree

namespace Q484.HeightGrid
open Q484.JointCrystal Q484.Crystal Q484.CrystalFull Q484.Signed.Direct Q484.Tensor
open Q484.Mixed Q484.Local Q484.Readout Q484.PositiveSection Q484.Smooth MvPolynomial

variable {ι I J₀ S F E Z W Y T : Type} [Field F] [NumberField F] [Field E]
    [Fintype (Col I J₀)] [DecidableEq (Col I J₀)] {n : ℕ}
    [Fintype ι] [Fintype I] [Fintype J₀] [Fintype S] [DecidableEq Y] [Fintype Y]

set_option maxHeartbeats 1800000 in
theorem chosen_signed_actual_degree (σ : F →+* E) (w shift : ℕ)
    (curve : I → S) (u₀ : S) (n₀ : ℕ) (row col : J₀ → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J₀ S) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)
    (z : Z → Y → ι × Fin 3 → F) (f : Z → MvPolynomial (ι × Fin 3) F)
    {J d len : ℕ} {H : Z → ℝ} {G : ℝ}
    (hd : ∀ t, (f t).totalDegree ≤ d) (hχ : ∀ i, (χ i).totalDegree ≤ 1)
    (hq : ∀ i, (q₀ i).totalDegree ≤ 1)
    (hf : ∀ t, jointEnvelope (K := F) (fun a => ∃ m,
      (rename (Sum.inl (β := FinalParam I J₀ S)) (f t)).coeff m = a) (H t))
    (hw : jointEnvelope (K := F) (fun a => ∃ i j m,
      (finalJetField curve u₀ n₀ row col χ q₀ label e c i j).coeff m = a) G)
    (scalar : Z → Y → F) (power : Z → ℕ) (expo : Z → J₀ → ℤ) (tor : Z → Y → J₀ → Fˣ)
    (words : W → List Z) (out : Matrix T (JetIndex n J × Y) F)
    (input : Matrix (JetIndex n J × Y) T F) (hlen : ∀ t, (words t).length ≤ len)
    (l : W × T) (k : T) :
    let extra := fun t y => finalJetExtra e (scalar t y) (power t)
      (finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ e (expo t) (tor t y))
    let op := fun t => (productJet J (fun y => jetConvolution
      (finalJetPolynomial curve u₀ n₀ row col χ q₀ label e c (z t y) (f t))
      (extra t y))).map (finalJetTranslate shift)
    (MvPolynomial.map σ (sliceMatrix (fun t => (op t).map (rename signedSlot)) words
      (manyScalarPolynomial F S (SignedSlot I J₀ S) w Sum.inr • out.map C) (input.map C) l k)).totalDegree ≤
      1 + 2*w + len*(d + 4*J + J) := by
  intro extra op
  refine chosen_signed_slice_degree_map σ w op words out input ?_ hlen l k
  intro t i j
  refine (finalJetTranslate_degree _).trans ?_
  refine productJet_conv_degree _ _ ?_ ?_ i j
  · intro y m hm
    rw [Nat.mul_comm 4 J]
    exact finalJetPolynomial_degree curve u₀ n₀ row col χ q₀ label e c (z t y) (f t)
      (hd t) hχ hq (hf t) hw m hm
  · intro y
    exact finalJetExtra_degree e (scalar t y) (power t) _
      (finalJetTorusPolynomial_degree curve u₀ n₀ row col χ q₀ e (expo t) (tor t y) hχ hq)

#print axioms chosen_signed_actual_degree
end Q484.HeightGrid
