import Q484.SignedFull.DirectFinalJetConvDegree
import Q484.SignedFull.DirectFinalJetTorusPoly
import Q484.SignedFull.DirectFinalJetExtra

namespace Q484.Signed.Direct
open Q484.Crystal Q484.Mixed Q484.Local MvPolynomial
noncomputable section
theorem finalJetExtra_degree {I J V F : Type} [Field F] {n L : ℕ}
    (e : Fin n ≃ Col I J) (x : F) (r : ℕ)
    (tor : (Fin n → ℕ) → MvPolynomial V F)
    (ht : ∀ k, (∑ i, k i) ≤ L → (tor k).totalDegree ≤ L)
    (k : Fin n → ℕ) (hk : (∑ i, k i) ≤ L) :
    (finalJetExtra e x r tor k).totalDegree ≤ L := by
  unfold finalJetExtra
  refine (jetConvolution_degree _ _ (A := 0) (B := L) ?_ ?_).trans (zero_add L).le
  · intro i _
    simp [finalScalarPolynomial]
  · exact fun i hi => ht i ((Finset.sum_le_sum fun t _ => hi t).trans hk)
variable {ι I J₀ C₀ F : Type} [Field F] [Fintype (Col I J₀)] [DecidableEq (Col I J₀)] {n : ℕ}
    [Fintype ι] [Fintype I] [Fintype J₀] [Fintype C₀]
    (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ) (row col : J₀ → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)
    {Y : Type} [DecidableEq Y] (z : Y → ι × Fin 3 → F) (f : MvPolynomial (ι × Fin 3) F)

theorem finalJetExtraConv_degree [NumberField F] {J d : ℕ} {H G : ℝ}
    (hd : f.totalDegree ≤ d) (hχ : ∀ i, (χ i).totalDegree ≤ 1)
    (hq : ∀ i, (q₀ i).totalDegree ≤ 1)
    (hf : jointEnvelope (K := F) (fun a => ∃ m,
      (rename (Sum.inl (β := FinalParam I J₀ C₀)) f).coeff m = a) H)
    (hw : jointEnvelope (K := F) (fun a => ∃ i j m,
      (finalJetField curve u₀ n₀ row col χ q₀ label e c i j).coeff m = a) G)
    (x : Y → F) (r : ℕ) (a : J₀ → ℤ) (ρ : Y → J₀ → Fˣ) :
    ∀ i j, (productJet J (fun y => jetConvolution
      (finalJetExtra e (x y) r (finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ e a (ρ y)))
      (finalJetPolynomial curve u₀ n₀ row col χ q₀ label e c (z y) f)) i j).totalDegree ≤
        J + (d + 4*J) := by
  refine finalJetConv_degree curve u₀ n₀ row col χ q₀ label e c z f hd hχ hq hf hw _ ?_
  intro y
  exact finalJetExtra_degree e (x y) r _
    (finalJetTorusPolynomial_degree curve u₀ n₀ row col χ q₀ e a (ρ y) hχ hq)

#print axioms finalJetExtraConv_degree
end
end Q484.Signed.Direct

