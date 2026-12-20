import Q484.SignedFull.DirectPsiSum
namespace Q484.Signed.Direct
open Q484.CrystalFull Q484.HeightGrid Q484.Smooth Q484.Arch Q484.Crystal MvPowerSeries
noncomputable section
variable {F V K Y T I J : Type} [Field F] [NormedField K] [IsUltrametricDist K]
  [DecidableEq Y] [Fintype I] [Fintype J] {n : ℕ}
theorem psiJetEstimate_cut (φ : F →+* K) (x : V → K) (L : ℕ) {ε : ℝ}
    (he : 0 ≤ ε) (z : MarkParam I J → MvPowerSeries (Fin n) K)
    (A : Y → (I ⊕ Fin 2) × Fin 3 → MvPowerSeries (Fin n) K)
    (r : Y → MvPowerSeries (Fin n) K) (Z : Y → J → (MvPowerSeries (Fin n) K)ˣ)
    (B : Y → Fin 2 × Fin 3 → MvPowerSeries (Fin n) K)
    (terms : ℕ → Finset T) (q : ℕ → T → MvPolynomial (ChosenGenerator I J) F)
    (index : ∀ h, T → Fin h → MarkParam I J) (c : I → F) (cut : ℕ)
    (P : ℕ → T → (ChosenGenerator I J →₀ ℕ) →
      Matrix (JetIndex n L × Y) (JetIndex n L × Y) (MvPolynomial V F))
    (ha : ∀ h ∈ Finset.range (cut+1), ∀ t ∈ terms h, ∀ m ∈ (q h t).support,
      psiJetEstimate φ x L ε (fun y =>
        finalJetPsiEval (C.comp φ) (fun i => z (.inl i)) (A y) (r y) (Z y)
          (directPsiPiece c (index h t) (q h t) m) *
        MvPolynomial.eval₂Hom (C.comp φ) (B y) (psiFixedPoly F m)) (P h t m)) :
    psiJetEstimate φ x L ε (fun y => MvPolynomial.eval₂Hom (MvPolynomial.eval₂Hom (C.comp φ) z)
      (psiChosenInput (A y) (r y) (Z y) (B y)) (chosenPsiCut terms q index c cut))
      (∑ h ∈ Finset.range (cut+1), ∑ t ∈ terms h, ∑ m ∈ (q h t).support, P h t m) := by
  simp only [directPsiCut_input]
  refine psiJetEstimate_sum φ x L he _ _ _ fun h hh => ?_
  refine psiJetEstimate_sum φ x L he _ _ _ fun t ht => ?_
  exact psiJetEstimate_sum φ x L he _ _ _ (ha h hh t ht)
#print axioms psiJetEstimate_cut
end
end Q484.Signed.Direct
