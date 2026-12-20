import Q484.SignedFull.DirectFinalJetPsiEval
import Q484.SignedFull.DirectFinalJetExtra
namespace Q484.Signed.Direct
open Q484.Mixed Q484.Crystal MvPowerSeries
variable {V X₀ J I F K : Type} [Fintype V] [Fintype X₀] [Fintype J] [Field F] [Field K]
  {n : ℕ}
set_option maxHeartbeats 800000 in
theorem finalJetPsi_coeff (φ : F →+* K) (marks : V → K)
    (T : X₀ → MvPowerSeries (Fin n) K) (e : Fin n ≃ Col I J)
    (x : K) (Z : J → (MvPowerSeries (Fin n) K)ˣ)
    (P : MvPolynomial (V ⊕ X₀ ⊕ Unit ⊕ (J × Bool)) F) (k : Fin n → ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm k)
      (finalJetPsiEval (C.comp φ) (C ∘ marks) T (C x + X (e.symm .scalar)) Z P) =
    ∑ m ∈ P.support, MvPolynomial.eval₂Hom φ marks (MvPolynomial.monomial (finalJetPsiMark m) 1) *
      jetConvolution (fun i => coeff (Finsupp.equivFunOnFinite.symm i)
        (MvPolynomial.aeval T (MvPolynomial.map φ
          (MvPolynomial.monomial (finalJetPsiEll m) (P.coeff m)))))
        (finalJetExtraValue e x (finalJetPsiScalar m) (fun i =>
          coeff (Finsupp.equivFunOnFinite.symm i)
            (∏ j, (↑(Z j ^ finalJetPsiWeight m j) : MvPowerSeries (Fin n) K)))) k := by
  have hc : MvPolynomial.eval₂Hom (C.comp φ) (C ∘ marks) =
      (C : K →+* MvPowerSeries (Fin n) K).comp (MvPolynomial.eval₂Hom φ marks) := by
    ext <;> simp
  have ht : MvPolynomial.eval₂Hom (C.comp φ) T =
      (MvPolynomial.aeval T).toRingHom.comp (MvPolynomial.map φ) := by
    ext <;> simp
    rfl
  rw [finalJetPsiEval_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hc, ht]
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [mul_assoc, mul_assoc, coeff_C_mul]
  have h (r : ℕ) (U : MvPowerSeries (Fin n) K) :
      finalJetExtraValue e x r (fun i => coeff (Finsupp.equivFunOnFinite.symm i) U) =
        (fun i => coeff (Finsupp.equivFunOnFinite.symm i) (finalScalarSeries e x r * U)) :=
    funext (finalJetExtraValue_coeff e x r U)
  rw [h, jetConvolution_coeff_mul]
  rfl
#print axioms finalJetPsi_coeff
end Q484.Signed.Direct
