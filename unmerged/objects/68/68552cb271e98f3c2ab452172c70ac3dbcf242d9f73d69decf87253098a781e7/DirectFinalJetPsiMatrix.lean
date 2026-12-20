import Q484.SignedFull.DirectFinalJetPsiSeries
import Q484.SignedFull.JetTransportProductCoeff
namespace Q484.Signed.Direct
open Q484.Smooth Q484.Arch Q484.Mixed Q484.Crystal MvPowerSeries
variable {Y : Type} [DecidableEq Y] {V X₀ J I F K : Type} [Fintype V] [Fintype X₀] [Fintype J] [Field F] [Field K] [CharZero K]
  {n : ℕ}
set_option maxHeartbeats 800000 in
theorem finalJetPsi_matrix (φ : F →+* K) (marks : V → K)
    (T : Y → X₀ → MvPowerSeries (Fin n) K) (e : Fin n ≃ Col I J)
    (x : Y → K) (y : Y → J → Kˣ) (v : J → Fin n → K)
    (P : MvPolynomial (V ⊕ X₀ ⊕ Unit ⊕ (J × Bool)) F) (L : ℕ) (a b : JetIndex n L × Y) :
    productJet L (fun t k => coeff (Finsupp.equivFunOnFinite.symm k)
      (finalJetPsiEval (C.comp φ) (C ∘ marks) (T t) (C (x t) + X (e.symm .scalar)) (fun j => finalJetTorusSeries (y t j) (v j)) P)) a b =
    ∑ m ∈ P.support, MvPolynomial.eval₂Hom φ marks (MvPolynomial.monomial (finalJetPsiMark m) 1) *
      productJet L (fun t => jetConvolution (fun i => coeff (Finsupp.equivFunOnFinite.symm i)
        (MvPolynomial.aeval (T t) (MvPolynomial.map φ
          (MvPolynomial.monomial (finalJetPsiEll m) (P.coeff m)))))
        (finalJetExtraValue e (x t) (finalJetPsiScalar m) (torusJet (y t) (finalJetPsiWeight m)
          (fun i => ∑ j, (finalJetPsiWeight m j : K) * v j i)))) a b := by
  simp only [productJet, shiftedJet, Matrix.of_apply, globalJetOrder, Equiv.coe_fn_mk]
  have aux {M : Type} (s : Finset M) (A B : M → K) (x : K) (p : Prop) [Decidable p]
      (hx : x = ∑ m ∈ s, A m * B m) :
      (if p then x else 0) = ∑ m ∈ s, A m * (if p then B m else 0) := by
    by_cases h : p <;> simp [h, hx]
  apply aux
  exact finalJetPsi_series φ marks _ e _ _ v P _
#print axioms finalJetPsi_matrix
end Q484.Signed.Direct

