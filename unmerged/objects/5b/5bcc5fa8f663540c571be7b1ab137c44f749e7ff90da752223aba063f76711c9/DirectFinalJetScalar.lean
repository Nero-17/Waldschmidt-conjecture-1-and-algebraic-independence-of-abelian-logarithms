import Q484.SignedFull.DirectFinalJetMap
import Q484.SignedFull.DirectFinalJetConvSeries

namespace Q484.Signed.Direct
open Q484.JointCrystal Q484.Crystal MvPowerSeries
noncomputable section
variable {I J S F K : Type} [Field F] [Field K] {n : ℕ}

def finalScalarSeries (e : Fin n ≃ Col I J) (x : F) (r : ℕ) : MvPowerSeries (Fin n) F :=
  (C x + X (e.symm .scalar)) ^ r

def finalScalarPolynomial (V : Type) (e : Fin n ≃ Col I J) (x : F) (r : ℕ)
    (d : Fin n →₀ ℕ) : MvPolynomial V F :=
  MvPolynomial.C (coeff d (finalScalarSeries e x r))

theorem finalScalarPolynomial_eval {V : Type} (φ : F →+* K) (z : V → K)
    (e : Fin n ≃ Col I J) (x : F) (r : ℕ) (d : Fin n →₀ ℕ) :
    MvPolynomial.eval₂Hom φ z (finalScalarPolynomial V e x r d) =
      coeff d (finalScalarSeries e (φ x) r) := by
  have eq : MvPowerSeries.map φ (finalScalarSeries e x r) = finalScalarSeries e (φ x) r := by
    simp [finalScalarSeries]
  rw [← eq, MvPowerSeries.coeff_map]
  simp [finalScalarPolynomial]

variable [Fintype (Col I J)] [DecidableEq (Col I J)]
theorem finalScalarSeries_actual (φ : F →+* K) (curve : I → S) (u : S) (n₀ : ℕ)
    (row col : J → I) (χ q : I → MvPolynomial (FinalParam I J S) F)
    (m : MarkIndex I J → K) (B : S → Matrix (Fin 2) (Fin 2) K)
    (e : Fin n ≃ Col I J) (x : K) (r : ℕ) :
    (C x + ∑ j, C (MvPolynomial.eval₂Hom φ (manyEntries m B)
      (finalJetMatrix F curve u n₀ row col χ q .scalar (e j))) * X j : MvPowerSeries (Fin n) K) ^ r =
      finalScalarSeries e x r := by
  have h (j : Fin n) : MvPolynomial.eval₂Hom φ (manyEntries m B)
      (finalJetMatrix F curve u n₀ row col χ q .scalar (e j)) =
      if j = e.symm .scalar then 1 else 0 := by
    rw [finalJetMatrix_map_entry]
    change (Pi.single (e j) 1 : Col I J → K) .scalar = _
    by_cases hj : j = e.symm .scalar
    · subst j
      simp
    · have hne : Col.scalar ≠ e j := fun h => hj (e.injective (h.symm.trans (e.apply_symm_apply _).symm))
      simp [Pi.single_apply,hne,hj]
  simp [h,finalScalarSeries,apply_ite C,ite_mul]

#print axioms finalScalarPolynomial_eval
#print axioms finalScalarSeries_actual
end
end Q484.Signed.Direct

