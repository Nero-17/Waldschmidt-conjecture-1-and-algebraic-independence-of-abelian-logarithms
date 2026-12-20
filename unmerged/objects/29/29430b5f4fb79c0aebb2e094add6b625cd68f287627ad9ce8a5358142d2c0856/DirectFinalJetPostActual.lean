import Q484.SignedFull.DirectFinalJetPost
import Q484.SignedFull.DirectFinalJetSeriesMul
import Q484.SignedFull.DirectFinalJetFixedAxis
namespace Q484.Signed.Direct
open Q484.CrystalFull Q484.Mixed Q484.Smooth Q484.Arch MvPowerSeries
variable {n : ℕ} {Y K F V : Type} [Fintype Y] [DecidableEq Y] [NormedField K]
  [IsUltrametricDist K] [NormedField F] [CharZero F] [CharZero K] {I J₀ : Type} [DecidableEq (Q484.Crystal.Col I J₀)]
theorem finalJet_post_actual (φ : F →+* K) (x : V → K) (J : ℕ)
    (A : Y → MvPowerSeries (Fin n) K)
    (P : Matrix (JetIndex n J × Y) (JetIndex n J × Y) (MvPolynomial V F))
    (re : Fin n ≃ Q484.Crystal.Col I J₀) (z : Y → Fin 2 × Fin 3 → F)
    (c : Fin 2 → F) (f : MvPolynomial (Fin 2 × Fin 3) F)
    {ε M : ℝ} (he : 0 ≤ ε) (hm : 0 ≤ M)
    (ha : ∀ i j, ‖productJet J (fun t k => coeff (Finsupp.equivFunOnFinite.symm k) (A t)) i j - MvPolynomial.eval₂Hom φ x (P i j)‖ ≤ ε)
    (hb : ∀ t (k : Fin n → ℕ), (∑ i, k i) < J → ‖φ (coeff (Finsupp.equivFunOnFinite.symm k) (MvPolynomial.aeval (finalJetFixedFamily re (z t) c) f))‖ ≤ M)
    (i j : JetIndex n J × Y) :
    ‖(productJet J (fun t k => coeff (Finsupp.equivFunOnFinite.symm k)
      (A t * MvPolynomial.aeval (finalJetFixedFamily re (φ ∘ z t) (φ ∘ c)) (MvPolynomial.map φ f)))) i j -
      MvPolynomial.eval₂Hom φ x ((P * (productJet J (fun t k =>
        coeff (Finsupp.equivFunOnFinite.symm k) (MvPolynomial.aeval (finalJetFixedFamily re (z t) c) f))).map
          (MvPolynomial.C : F →+* MvPolynomial V F)) i j)‖ ≤ ε*M := by
  let B := fun t => MvPolynomial.aeval (finalJetFixedFamily re (z t) c) f
  have hh (t : Y) : MvPolynomial.aeval (finalJetFixedFamily re (φ ∘ z t) (φ ∘ c))
      (MvPolynomial.map φ f) = MvPowerSeries.map φ (B t) := by
    ext d
    rw [coeff_map]
    exact (finalJetFixedFamily_coeff_map φ re (z t) c d f).symm
  simp only [hh]
  rw [productJet_series_mul J A (fun t => MvPowerSeries.map φ (B t))]
  exact finalJet_post φ x J _ P B he hm ha hb i j
#print axioms finalJet_post_actual
end Q484.Signed.Direct

