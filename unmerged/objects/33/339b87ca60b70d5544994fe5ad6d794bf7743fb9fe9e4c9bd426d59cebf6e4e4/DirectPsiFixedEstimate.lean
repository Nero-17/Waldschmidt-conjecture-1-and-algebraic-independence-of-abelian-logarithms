import Q484.SignedFull.DirectPsiCutEstimate
namespace Q484.Signed.Direct
open Q484.CrystalFull Q484.HeightGrid Q484.Smooth Q484.Arch Q484.Crystal MvPowerSeries
noncomputable section
variable {F V K Y T I J : Type} [NormedField F] [CharZero F]  [Fintype Y] [DecidableEq (Col I J)] [NormedField K] [CharZero K] [IsUltrametricDist K]
  [DecidableEq Y] [Fintype I] [Fintype J] {n : ℕ}
set_option maxHeartbeats 750000 in
theorem psiJetEstimate_fixed (φ : F →+* K) (x : V → K) (L : ℕ) (target d : ℝ)
    (z : MarkParam I J → MvPowerSeries (Fin n) K)
    (A : Y → (I ⊕ Fin 2) × Fin 3 → MvPowerSeries (Fin n) K)
    (r : Y → MvPowerSeries (Fin n) K) (Z : Y → J → (MvPowerSeries (Fin n) K)ˣ)
    (re : Fin n ≃ Col I J) (b : Y → Fin 2 × Fin 3 → F) (g : Fin 2 → F)
    (terms : ℕ → Finset T) (q : ℕ → T → MvPolynomial (ChosenGenerator I J) F)
    (index : ∀ h, T → Fin h → MarkParam I J) (c : I → F) (cut : ℕ)
    (P : ℕ → T → (ChosenGenerator I J →₀ ℕ) →
      Matrix (JetIndex n L × Y) (JetIndex n L × Y) (MvPolynomial V F))
    (ha : ∀ h ∈ Finset.range (cut+1), ∀ t ∈ terms h, ∀ m ∈ (q h t).support,
      finalPostResult φ x L (psiJet L (fun y =>
        finalJetPsiEval (C.comp φ) (fun i => z (.inl i)) (A y) (r y) (Z y)
          (directPsiPiece c (index h t) (q h t) m))) (P h t m) (target+d/40))
    (hb : ∀ h ∈ Finset.range (cut+1), ∀ t ∈ terms h, ∀ m ∈ (q h t).support,
      ∀ y (k : Fin n → ℕ), (∑ i, k i) < L →
      ‖φ (coeff (Finsupp.equivFunOnFinite.symm k)
        (MvPolynomial.aeval (finalJetFixedFamily re (b y) g) (psiFixedPoly F m)))‖ ≤ (2:ℝ)^d) :
    psiJetEstimate φ x L ((2:ℝ)^(-40*target)) (fun y => MvPolynomial.eval₂Hom
      (MvPolynomial.eval₂Hom (C.comp φ) z)
      (psiChosenInput (A y) (r y) (Z y) (finalJetFixedFamily re (φ ∘ b y) (φ ∘ g)))
        (chosenPsiCut terms q index c cut))
      (∑ h ∈ Finset.range (cut+1), ∑ t ∈ terms h, ∑ m ∈ (q h t).support,
        P h t m * (psiJet L (fun y => MvPolynomial.aeval
          (finalJetFixedFamily re (b y) g) (psiFixedPoly F m))).map
          (MvPolynomial.C : F →+* MvPolynomial V F)) := by
  refine psiJetEstimate_cut φ x L (by positivity) z A r Z
    (fun y => finalJetFixedFamily re (φ ∘ b y) (φ ∘ g)) terms q index c cut
    (fun h t m => P h t m * (psiJet L (fun y => MvPolynomial.aeval
      (finalJetFixedFamily re (b y) g) (psiFixedPoly F m))).map
      (MvPolynomial.C : F →+* MvPolynomial V F)) ?_
  intro h hh t ht m hm
  have he (y : Y) : MvPolynomial.eval₂Hom (C.comp φ) (finalJetFixedFamily re (φ ∘ b y) (φ ∘ g)) =
      (MvPolynomial.aeval (finalJetFixedFamily re (φ ∘ b y) (φ ∘ g))).toRingHom.comp (MvPolynomial.map φ) := by
    ext <;> simp
    rfl
  simp only [he, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  exact finalJet_post_budget φ x L _ (P h t m) re b g (psiFixedPoly F m) target d
    (ha h hh t ht m hm) (hb h hh t ht m hm)
#print axioms psiJetEstimate_fixed
end
end Q484.Signed.Direct

