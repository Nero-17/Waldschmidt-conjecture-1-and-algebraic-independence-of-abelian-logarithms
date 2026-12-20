import Q484.Readout.ChartDenExists
import Q484.SignedFull.DirectFinalJetConvIdeal
import Q484.Local.DiscIndices

namespace Q484.Signed.Direct
open Q484.Mixed Q484.HeightGrid Q484.Smooth Q484.Local Q484.Readout NumberField
variable {F V Y Λ : Type} [Field F] [NumberField F] {n : ℕ}

theorem finalJetFixedIdeal [Finite Y] (s : Finset Λ) (J : ℕ)
    (P : Λ → Y → MvPowerSeries (Fin n) F) :
    ∃ D : Ideal (𝓞 F), D ≠ ⊥ ∧ ∀ l ∈ s, ∀ y k, (∑ i, k i) ≤ J →
      IdealClears D (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k) (P l y)) := by
  obtain ⟨D,hD,h⟩ := finiteIdealClears (fun t : ↥s × Y × ↥(discIndices n J) =>
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm t.2.2.val) (P t.1.val t.2.1))
  exact ⟨D,hD,fun l hl y k hk => h (⟨l,hl⟩,y,⟨k,(mem_discIndices n J k).mpr hk⟩)⟩

theorem finalJetFixedIdeal_conv [Finite Y] (s : Finset Λ) (J : ℕ)
    (P : Λ → Y → MvPowerSeries (Fin n) F) :
    ∃ D : Ideal (𝓞 F), D ≠ ⊥ ∧ ∀ l ∈ s, ∀ y (E : Ideal (𝓞 F))
      (extra : (Fin n → ℕ) → MvPolynomial V F) (k : Fin n → ℕ),
      (∑ i, k i) ≤ J → (∀ i ≤ k, gridIdealClear E (extra i)) →
      gridIdealClear (D * E) (jetConvolution (fun i => MvPolynomial.C
        (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm i) (P l y))) extra k) := by
  obtain ⟨D,hD,h⟩ := finalJetFixedIdeal s J P
  refine ⟨D,hD,?_⟩
  intro l hl y E extra k hk he
  exact jetConvolution_ideal (fun i hi => gridIdealClear.of_scalar
    (h l hl y i ((Finset.sum_le_sum fun t _ => hi t).trans hk))) he

#print axioms finalJetFixedIdeal_conv
end Q484.Signed.Direct
