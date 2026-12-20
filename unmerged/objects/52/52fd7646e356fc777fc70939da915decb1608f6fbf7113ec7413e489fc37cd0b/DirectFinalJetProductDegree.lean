import Q484.SignedFull.DirectFinalJetPolynomial
import Q484.MixedFull.ProductJet

namespace Q484.Signed.Direct
open Q484.Crystal Q484.Mixed Q484.Local Q484.Readout Q484.PositiveSection MvPolynomial
noncomputable section
variable {ι I J₀ C₀ F : Type} [Field F] [DecidableEq (Col I J₀)] {n : ℕ}
    [Fintype ι] [Fintype I] [Fintype J₀] [Fintype C₀]
    (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ) (row col : J₀ → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)
    {Y : Type} [DecidableEq Y] (z : Y → ι × Fin 3 → F) (f : MvPolynomial (ι × Fin 3) F)

theorem finalJetProduct_degree [NumberField F] {J d : ℕ} {H G : ℝ}
    (hd : f.totalDegree ≤ d) (hχ : ∀ i, (χ i).totalDegree ≤ 1)
    (hq : ∀ i, (q₀ i).totalDegree ≤ 1)
    (hf : jointEnvelope (K := F) (fun a => ∃ m,
      (rename (Sum.inl (β := FinalParam I J₀ C₀)) f).coeff m = a) H)
    (hw : jointEnvelope (K := F) (fun a => ∃ i j m,
      (finalJetField curve u₀ n₀ row col χ q₀ label e c i j).coeff m = a) G)
    : ∀ i j, (productJet J (fun y k =>
      finalJetPolynomial curve u₀ n₀ row col χ q₀ label e c (z y) f k) i j).totalDegree ≤ d + 4*J := by
  rw [Nat.mul_comm 4 J]
  exact productJet_degree _ _ fun y k hk =>
    finalJetPolynomial_degree curve u₀ n₀ row col χ q₀ label e c (z y) f hd hχ hq hf hw k hk

#print axioms finalJetProduct_degree
end
end Q484.Signed.Direct
