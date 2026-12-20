import Q484.SignedFull.DirectFinalJetSignedSlot
import Q484.SignedFull.DirectFinalJetExtraDegree

namespace Q484.Signed.Direct
open Q484.Crystal Q484.Mixed Q484.Local Q484.JointCrystal Q484.Smooth Q484.Arch MvPolynomial
set_option maxHeartbeats 1800000
variable {ι I J₀ C₀ F Y Λ : Type} [Field F] [Fintype (Col I J₀)] [DecidableEq (Col I J₀)]
    [Fintype ι] [Fintype I] [Fintype J₀] [Fintype C₀] [DecidableEq Y] {n : ℕ}

theorem finalJetWeightedSum_degree (shift : ℕ) (s : Finset Λ)
    (factor P : Λ → MvPolynomial (FinalParam I J₀ C₀) F) {D degFactor : ℕ}
    (hfactor : ∀ l ∈ s, (factor l).totalDegree ≤ degFactor)
    (hp : ∀ l ∈ s, (P l).totalDegree ≤ D) :
    (rename signedSlot (finalJetTranslate shift (∑ l ∈ s, factor l * P l))).totalDegree ≤
      D + degFactor := by
  refine (finalJetSigned_degree _).trans ((totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun l hl => ?_))
  rw [Nat.add_comm D]
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (hfactor l hl) (hp l hl))

theorem finalJetManyWeighted_degree [NumberField F]
    (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ) (row col : J₀ → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)
    (z : Y → ι × Fin 3 → F) (s : Finset Λ) (f : Λ → MvPolynomial (ι × Fin 3) F)
    (scalar : Y → F) (power : Λ → ℕ) (expo : Λ → J₀ → ℤ) (tor : Y → J₀ → Fˣ)
    (factor : Λ → MvPolynomial (FinalParam I J₀ C₀) F)
    (shift J : ℕ) {d degFactor : ℕ} {H : Λ → ℝ} {G : ℝ}
    (hd : ∀ l ∈ s, (f l).totalDegree ≤ d) (hχ : ∀ i, (χ i).totalDegree ≤ 1)
    (hq : ∀ i, (q₀ i).totalDegree ≤ 1)
    (hf : ∀ l ∈ s, jointEnvelope (K := F) (fun a => ∃ m,
      (rename (Sum.inl (β := FinalParam I J₀ C₀)) (f l)).coeff m = a) (H l))
    (hw : jointEnvelope (K := F) (fun a => ∃ i j m,
      (finalJetField curve u₀ n₀ row col χ q₀ label e c i j).coeff m = a) G)
    (hfactor : ∀ l ∈ s, (factor l).totalDegree ≤ degFactor) (a b : JetIndex n J × Y) :
    (rename signedSlot (finalJetTranslate shift (∑ l ∈ s, factor l * productJet J (fun t =>
      jetConvolution (finalJetPolynomial curve u₀ n₀ row col χ q₀ label e c (z t) (f l))
        (finalJetExtra e (scalar t) (power l)
          (finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ e (expo l) (tor t)))) a b))).totalDegree ≤
      d + 5*J + degFactor := by
  refine finalJetWeightedSum_degree shift s factor _ hfactor ?_
  intro l hl
  rw [show d + 5*J = (d + J*4) + J by omega]
  refine productJet_conv_degree _ _ ?_ ?_ a b
  · intro y
    exact finalJetPolynomial_degree curve u₀ n₀ row col χ q₀ label e c (z y) (f l)
      (hd l hl) hχ hq (hf l hl) hw
  · intro y
    exact finalJetExtra_degree e (scalar y) (power l) _
      (finalJetTorusPolynomial_degree curve u₀ n₀ row col χ q₀ e (expo l) (tor y) hχ hq)

#print axioms finalJetManyWeighted_degree
end Q484.Signed.Direct
