import Q484.MixedFull.CorrectedTorusEnvelope
import Q484.MixedFull.ProductJetEnvelope
import Q484.MixedFull.TrimEnvelope

namespace Q484.QuantTheta
open Q484.Mixed MvPolynomial Q484.Local Q484.Smooth Q484.HeightGrid
open scoped Classical
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
variable {F I T Ω G : Type} [Field F] [Fintype I] [Fintype T] {d : ℕ}

theorem correctedJoint [NumberField F] [Fintype G] [DecidableEq G]
    (J cut N D : ℕ) (A H : ℝ) (row : G → ℕ) (ζ : G → T → Fˣ) (χ : Ω → T → ℤ)
    (t : Fin d) (W : Ω → G → Fin d → MvPolynomial (I ⊕ T) F)
    (hN : 0 < N) (hrow : ∀ y, row y ≤ N) (hζ : ∀ y i, (ζ y i : F) ^ N = 1)
    (hχ : ∀ u, (∑ i, |(χ u i : ℝ)|) ≤ A)
    (hw : ∀ u y i, (W u y i).totalDegree ≤ D)
    (hW : jointEnvelope (K := F) (fun z => ∃ u y i m, (W u y i).coeff m = z) H)
    (P : Ω → G → (Fin d → ℕ) → MvPolynomial (I ⊕ T) F)
    (D₁ : ℕ) (H₁ : ℝ)
    (hp : ∀ u y j, (∑ i, j i) ≤ J → (P u y j).totalDegree ≤ D₁)
    (hP : jointEnvelope (K := F) (fun z => ∃ u y j, (∑ i, j i) ≤ J ∧
      ∃ m, (P u y j).coeff m = z) H₁)
    (trim : Matrix (JetIndex d J × G) (JetIndex d J × G) F)
    (Htrim : ℝ) (htrim : jointEnvelope (fun z => ∃ k j, trim k j = z) Htrim) :
    let Q := fun u y => correctedTorusJet I (row y) N (ζ y) (χ u) t (W u y) cut
    let Y := JetIndex d J × G
    let raw := fun u => productJet J (fun y => jetConvolution (P u y) (Q u y))
    let H₂ := ((Real.log ((N ^ cut * cut.factorial : ℕ) : ℝ) + cut * Real.log (max 1 A)) +
        (Real.log (J.factorial : ℝ) + J * Real.log (max 1 A)) +
        Real.log (((Fintype.card (Fin (cut+1)) : ℝ) + 1) *
          ((cut : ℝ) + 1) ^ Fintype.card (I ⊕ T)) +
        (J * (H + Real.log (2 * ((D : ℝ) + 1) ^ Fintype.card (I ⊕ T))) + Real.log (J.factorial : ℝ)) +
        Real.log (((Fintype.card (JetIndex d (J+1)) : ℝ) + 1) *
          ((cut : ℝ) + 1) ^ Fintype.card (I ⊕ T)))
    (∀ u y j, (∑ i, j i) ≤ J → (Q u y j).totalDegree ≤ cut + J * D) ∧
    jointEnvelope (K := F) (fun z => ∃ u i j m,
      ((raw u * trim.map (C : F →+* MvPolynomial (I ⊕ T) F) :
        Matrix Y Y (MvPolynomial (I ⊕ T) F)) i j).coeff m = z)
      (H₁ + H₂ + Real.log (((Fintype.card (JetIndex d (J+1)) : ℝ) + 1) *
        ((D₁ : ℝ) + 1) ^ Fintype.card (I ⊕ T)) + Htrim +
        Real.log ((Fintype.card Y : ℝ) + 1)) := by
  intro Q Y raw H₂
  have hq : ∀ u y j, (∑ i, j i) ≤ J → (Q u y j).totalDegree ≤ cut + J * D :=
    fun u y j hj => correctedTorusJet_degree _ _ _ _ _ _ _ _ hj (hw u y)
  refine ⟨hq,trimEnvelope raw trim ?_ htrim⟩
  exact productJetEnvelope P Q D₁ (cut + J * D) H₁ H₂ hp hq hP
    (correctedTorusJetEnvelope J cut N D A H row ζ χ t W hN hrow hζ hχ hw hW)

#print axioms correctedJoint
end Q484.QuantTheta
