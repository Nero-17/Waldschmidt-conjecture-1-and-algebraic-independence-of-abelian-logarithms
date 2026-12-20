import Q484.SignedFull.DirectFinalJetScalar
import Q484.SignedFull.DirectFinalJetTorus

namespace Q484.Signed.Direct
open Q484.Crystal Q484.Mixed MvPowerSeries
noncomputable section
variable {I J V F K : Type} [Field F] [Field K] {n : ℕ}

def finalJetExtra (e : Fin n ≃ Col I J) (x : F) (r : ℕ)
    (tor : (Fin n → ℕ) → MvPolynomial V F) (k : Fin n → ℕ) :=
  jetConvolution (fun i => finalScalarPolynomial V e x r (Finsupp.equivFunOnFinite.symm i)) tor k

def finalJetExtraValue (e : Fin n ≃ Col I J) (x : F) (r : ℕ)
    (tor : (Fin n → ℕ) → F) (k : Fin n → ℕ) :=
  jetConvolution (fun i => coeff (Finsupp.equivFunOnFinite.symm i) (finalScalarSeries e x r)) tor k

theorem finalJetExtra_eval (φ : F →+* K) (z : V → K) (e : Fin n ≃ Col I J) (x : F) (r : ℕ)
    (tor : (Fin n → ℕ) → MvPolynomial V F) (k : Fin n → ℕ) :
    MvPolynomial.eval₂Hom φ z (finalJetExtra e x r tor k) =
      finalJetExtraValue e (φ x) r (fun i => MvPolynomial.eval₂Hom φ z (tor i)) k := by
  simp only [finalJetExtra, finalJetExtraValue, jetConvolution, map_sum, map_mul,
    finalScalarPolynomial_eval]

theorem finalJetExtraValue_map (φ : F →+* K) (e : Fin n ≃ Col I J) (x : F) (r : ℕ)
    (tor : (Fin n → ℕ) → F) (k : Fin n → ℕ) :
    φ (finalJetExtraValue e x r tor k) =
      finalJetExtraValue e (φ x) r (fun i => φ (tor i)) k := by
  have h (i : Fin n →₀ ℕ) : φ (coeff i (finalScalarSeries e x r)) =
      coeff i (finalScalarSeries e (φ x) r) := by
    rw [← MvPowerSeries.coeff_map]
    simp [finalScalarSeries]
  simp only [finalJetExtraValue, jetConvolution, map_sum, map_mul, h]

theorem finalJetExtraValue_coeff (e : Fin n ≃ Col I J) (x : F) (r : ℕ)
    (T : MvPowerSeries (Fin n) F) (k : Fin n → ℕ) :
    finalJetExtraValue e x r (fun i => coeff (Finsupp.equivFunOnFinite.symm i) T) k =
      coeff (Finsupp.equivFunOnFinite.symm k) (finalScalarSeries e x r * T) :=
  jetConvolution_coeff_mul _ _ _

theorem finalJetExtra_eval_coeff (φ : F →+* K) (z : V → K) (e : Fin n ≃ Col I J)
    (x : F) (r : ℕ) (tor : (Fin n → ℕ) → MvPolynomial V F) (T : MvPowerSeries (Fin n) K)
    (ht : ∀ i, MvPolynomial.eval₂Hom φ z (tor i) = coeff (Finsupp.equivFunOnFinite.symm i) T)
    (k : Fin n → ℕ) :
    MvPolynomial.eval₂Hom φ z (finalJetExtra e x r tor k) =
      coeff (Finsupp.equivFunOnFinite.symm k) (finalScalarSeries e (φ x) r * T) := by
  rw [finalJetExtra_eval, ← finalJetExtraValue_coeff, funext ht]

#print axioms finalJetExtra_eval_coeff
#print axioms finalJetExtraValue_map
end
end Q484.Signed.Direct
