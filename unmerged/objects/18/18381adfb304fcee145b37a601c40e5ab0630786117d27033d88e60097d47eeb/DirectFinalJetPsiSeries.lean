import Q484.SignedFull.DirectFinalJetPsiCoeff
import Q484.SignedFull.DirectFinalJetTorusSeries
namespace Q484.Signed.Direct
open Q484.Mixed Q484.Crystal MvPowerSeries
variable {V X₀ J I F K : Type} [Fintype V] [Fintype X₀] [Fintype J] [Field F] [Field K] [CharZero K]
  {n : ℕ}
set_option maxHeartbeats 800000 in
theorem finalJetPsi_series (φ : F →+* K) (marks : V → K)
    (T : X₀ → MvPowerSeries (Fin n) K) (e : Fin n ≃ Col I J)
    (x : K) (y : J → Kˣ) (v : J → Fin n → K)
    (P : MvPolynomial (V ⊕ X₀ ⊕ Unit ⊕ (J × Bool)) F) (k : Fin n → ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm k)
      (finalJetPsiEval (C.comp φ) (C ∘ marks) T (C x + X (e.symm .scalar)) (fun j => finalJetTorusSeries (y j) (v j)) P) =
    ∑ m ∈ P.support, MvPolynomial.eval₂Hom φ marks (MvPolynomial.monomial (finalJetPsiMark m) 1) *
      jetConvolution (fun i => coeff (Finsupp.equivFunOnFinite.symm i)
        (MvPolynomial.aeval T (MvPolynomial.map φ
          (MvPolynomial.monomial (finalJetPsiEll m) (P.coeff m)))))
        (finalJetExtraValue e x (finalJetPsiScalar m) (torusJet y (finalJetPsiWeight m)
          (fun i => ∑ j, (finalJetPsiWeight m j : K) * v j i))) k := by
  simp only [finalJetPsi_coeff, finalJetTorusSeries_coeff]
#print axioms finalJetPsi_series
end Q484.Signed.Direct

