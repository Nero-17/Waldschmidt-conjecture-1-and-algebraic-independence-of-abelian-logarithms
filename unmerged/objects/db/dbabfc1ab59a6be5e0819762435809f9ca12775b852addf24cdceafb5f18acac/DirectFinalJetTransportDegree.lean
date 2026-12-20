import Q484.SignedFull.DirectFinalJetProductDegree
import Q484.CrystalFull.JetCentralTransport
open Q484.CrystalFull

namespace Q484.Signed.Direct
open Q484.Crystal Q484.Mixed Q484.Local Q484.Readout Q484.PositiveSection MvPolynomial
noncomputable section
variable {ι I J₀ C₀ F : Type} [Field F] [DecidableEq (Col I J₀)] {n : ℕ}
    [Fintype ι] [Fintype I] [Fintype J₀] [Fintype C₀]
    (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ) (row col : J₀ → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)
    {Y : Type} [DecidableEq Y] (z : Y → ι × Fin 3 → F) (f : MvPolynomial (ι × Fin 3) F)

theorem finalJetTransport_degree [NumberField F] (Δ : Polynomial F)
    (D : Derivation F (MvPolynomial (HorizontalCoordinates ι) F)
      (MvPolynomial (HorizontalCoordinates ι) F)) :
    ∃ k : ℕ, ∀ (u : F) (H J : ℕ) (A G : ℝ),
    (∀ i, (χ i).totalDegree ≤ 1) → (∀ i, (q₀ i).totalDegree ≤ 1) →
    jointEnvelope (K := F) (fun a => ∃ m,
      (rename (Sum.inl (β := FinalParam I J₀ C₀))
        (centralTransport Δ D (rename Sum.inl f) u H)).coeff m = a) A →
    jointEnvelope (K := F) (fun a => ∃ i j m,
      (finalJetField curve u₀ n₀ row col χ q₀ label e c i j).coeff m = a) G →
    ∀ i j, (productJet J (fun y b =>
      finalJetPolynomial curve u₀ n₀ row col χ q₀ label e c (z y)
        (centralTransport Δ D (rename Sum.inl f) u H) b) i j).totalDegree ≤
          f.totalDegree + H*k + 4*J := by
  obtain ⟨k,hk⟩ := centralTransport_degree Δ D
  refine ⟨k,?_⟩
  intro u H J A G hχ hq hf hw
  exact finalJetProduct_degree curve u₀ n₀ row col χ q₀ label e c z _
    ((hk (rename Sum.inl f) u H).trans
      (Nat.add_le_add_right (totalDegree_rename_le _ _) _)) hχ hq hf hw

#print axioms finalJetTransport_degree
end
end Q484.Signed.Direct
