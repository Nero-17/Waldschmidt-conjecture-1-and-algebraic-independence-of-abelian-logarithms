import Q484.SignedFull.DirectFinalJetPolynomial
import Q484.SignedFull.DirectFinalJetProduct
import Q484.MixedFull.JetConvolution

namespace Q484.Signed.Direct
open Q484.Crystal Q484.Mixed Q484.Local Q484.Readout Q484.PositiveSection MvPolynomial
noncomputable section
theorem productJet_conv_degree {Y V F : Type} [DecidableEq Y] [Field F]
    {n J a b : ℕ} (P Q : Y → (Fin n → ℕ) → MvPolynomial V F)
    (hp : ∀ y k, (∑ t, k t) ≤ J → (P y k).totalDegree ≤ a)
    (hq : ∀ y k, (∑ t, k t) ≤ J → (Q y k).totalDegree ≤ b) :
    ∀ i j, (productJet J (fun y => jetConvolution (P y) (Q y)) i j).totalDegree ≤ a+b := by
  refine productJet_degree _ _ ?_
  intro y k hk
  exact jetConvolution_degree (P y) (Q y)
    (fun t ht => hp y t ((Finset.sum_le_sum fun l _ => ht l).trans hk))
    (fun t ht => hq y t ((Finset.sum_le_sum fun l _ => ht l).trans hk))

variable {ι I J₀ C₀ F : Type} [Field F] [DecidableEq (Col I J₀)] {n : ℕ}
    [Fintype ι] [Fintype I] [Fintype J₀] [Fintype C₀]
    (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ) (row col : J₀ → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)
    {Y : Type} [DecidableEq Y] (z : Y → ι × Fin 3 → F) (f : MvPolynomial (ι × Fin 3) F)

theorem finalJetConv_degree [NumberField F] {J d a : ℕ} {H G : ℝ}
    (hd : f.totalDegree ≤ d) (hχ : ∀ i, (χ i).totalDegree ≤ 1)
    (hq : ∀ i, (q₀ i).totalDegree ≤ 1)
    (hf : jointEnvelope (K := F) (fun a => ∃ m,
      (rename (Sum.inl (β := FinalParam I J₀ C₀)) f).coeff m = a) H)
    (hw : jointEnvelope (K := F) (fun a => ∃ i j m,
      (finalJetField curve u₀ n₀ row col χ q₀ label e c i j).coeff m = a) G)
    (P : Y → (Fin n → ℕ) → MvPolynomial (FinalParam I J₀ C₀) F)
    (hp : ∀ y k, (∑ t, k t) ≤ J → (P y k).totalDegree ≤ a) :
    ∀ i j, (productJet J (fun y => jetConvolution (P y)
      (finalJetPolynomial curve u₀ n₀ row col χ q₀ label e c (z y) f)) i j).totalDegree ≤
        a + (d + 4*J) := by
  rw [Nat.mul_comm 4 J]
  exact productJet_conv_degree P _ hp fun y k hk =>
    finalJetPolynomial_degree curve u₀ n₀ row col χ q₀ label e c (z y) f hd hχ hq hf hw k hk

#print axioms productJet_conv_degree
#print axioms finalJetConv_degree
end
end Q484.Signed.Direct
