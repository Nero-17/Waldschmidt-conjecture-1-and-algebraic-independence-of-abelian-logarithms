import Q484.SignedFull.DirectFinalJetFixedIdeal
import Q484.SignedFull.DirectFinalJetFixedAxis
import Q484.SignedFull.DirectFinalJetExtra

namespace Q484.Signed.Direct
open Q484.Crystal Q484.Mixed Q484.HeightGrid Q484.Smooth NumberField
variable {F V Y Λ I J : Type} [NormedField F] [NumberField F] [Finite Y]
    [DecidableEq (Col I J)] {n : ℕ} (re : Fin n ≃ Col I J)
    (z : Y → Fin 2 × Fin 3 → F) (c : Fin 2 → F) (s : Finset Λ)
    (f : Λ → MvPolynomial (Fin 2 × Fin 3) F) (L : ℕ)

theorem finalJetFixedFamily_clear :
    ∃ D : Ideal (𝓞 F), D ≠ ⊥ ∧ ∀ l ∈ s, ∀ y k, (∑ i, k i) ≤ L →
      IdealClears D (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k)
        (MvPolynomial.aeval (finalJetFixedFamily re (z y) c) (f l))) :=
  finalJetFixedIdeal s L (fun l y => MvPolynomial.aeval (finalJetFixedFamily re (z y) c) (f l))

theorem finalJetFixedFamily_extra_clear :
    ∃ D : Ideal (𝓞 F), D ≠ ⊥ ∧ ∀ l ∈ s, ∀ y (E : Ideal (𝓞 F)) (x : F) (r : ℕ)
      (tor : (Fin n → ℕ) → F) (k : Fin n → ℕ),
      (∑ i, k i) ≤ L → (∀ i ≤ k, IdealClears E (finalJetExtraValue re x r tor i)) →
      gridIdealClear (D * E) (jetConvolution (fun i => MvPolynomial.C
        (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm i)
          (MvPolynomial.aeval (finalJetFixedFamily re (z y) c) (f l))))
        (fun i => (MvPolynomial.C (finalJetExtraValue re x r tor i) : MvPolynomial V F)) k) := by
  obtain ⟨D,hD,h⟩ := finalJetFixedIdeal_conv (V:=V) s L
    (fun l y => MvPolynomial.aeval (finalJetFixedFamily re (z y) c) (f l))
  exact ⟨D,hD,fun l hl y E x r tor k hk he =>
    h l hl y E _ k hk (fun i hi => gridIdealClear.of_scalar (he i hi))⟩

#print axioms finalJetFixedFamily_clear
#print axioms finalJetFixedFamily_extra_clear
end Q484.Signed.Direct
