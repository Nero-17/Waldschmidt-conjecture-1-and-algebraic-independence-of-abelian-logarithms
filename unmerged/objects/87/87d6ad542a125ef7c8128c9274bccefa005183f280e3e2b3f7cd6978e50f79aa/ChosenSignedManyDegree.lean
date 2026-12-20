import Q484.HeightFull.ChosenSignedSliceDegree
import Q484.SignedFull.DirectFinalJetExtraDegree

namespace Q484.HeightGrid
open Q484.JointCrystal Q484.Crystal Q484.CrystalFull Q484.Signed.Direct Q484.Tensor
open Q484.Mixed Q484.Local Q484.Readout Q484.PositiveSection Q484.Smooth MvPolynomial

variable {ι I J₀ S F Λ Y : Type} [Field F] [NumberField F]
    [Fintype (Col I J₀)] [DecidableEq (Col I J₀)] {n : ℕ}
    [Fintype ι] [Fintype I] [Fintype J₀] [Fintype S] [DecidableEq Y] [Fintype Y]

set_option maxHeartbeats 1800000 in
theorem chosen_signed_many_degree (shift : ℕ)
    (curve : I → S) (u₀ : S) (n₀ : ℕ) (row col : J₀ → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J₀ S) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)
    (z : Y → ι × Fin 3 → F) (s : Finset Λ) (Q : Λ → MvPolynomial (ι × Fin 3) F)
    {J d : ℕ} {H : Λ → ℝ} {G : ℝ}
    (hd : ∀ l ∈ s, (Q l).totalDegree ≤ d) (hχ : ∀ i, (χ i).totalDegree ≤ 1)
    (hq : ∀ i, (q₀ i).totalDegree ≤ 1)
    (hf : ∀ l ∈ s, jointEnvelope (K := F) (fun a => ∃ m,
      (rename (Sum.inl (β := FinalParam I J₀ S)) (Q l)).coeff m = a) (H l))
    (hw : jointEnvelope (K := F) (fun a => ∃ i j m,
      (finalJetField curve u₀ n₀ row col χ q₀ label e c i j).coeff m = a) G)
    (scalar : Y → F) (power : Λ → ℕ) (expo : Λ → J₀ → ℤ) (tor : Y → J₀ → Fˣ)
    (a b : JetIndex n J × Y) :
    let extra := fun l t => finalJetExtra e (scalar t) (power l)
      (finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ e (expo l) (tor t))
    (finalJetTranslate shift (∑ l ∈ s, productJet J (fun t =>
      jetConvolution (fun m => finalJetPolynomial curve u₀ n₀ row col χ q₀ label e c
        (z t) (Q l) m) (extra l t)) a b)).totalDegree ≤ d + 4*J + J := by
  intro extra
  refine (finalJetTranslate_degree _).trans ?_
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun l hl => ?_)
  refine productJet_conv_degree _ _ ?_ ?_ a b
  · intro y m hm
    rw [Nat.mul_comm 4 J]
    exact finalJetPolynomial_degree curve u₀ n₀ row col χ q₀ label e c (z y) (Q l)
      (hd l hl) hχ hq (hf l hl) hw m hm
  · intro y
    exact finalJetExtra_degree e (scalar y) (power l) _
      (finalJetTorusPolynomial_degree curve u₀ n₀ row col χ q₀ e (expo l) (tor y) hχ hq)

#print axioms chosen_signed_many_degree
end Q484.HeightGrid

