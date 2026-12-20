import Q484.SignedFull.Projection

namespace Q484.Signed
open PowerSeries
variable {L W : Type} [Field L] [AddCommGroup W] [Module L W]
    (coord : W ≃ₗ[L] (Fin 2 → L)) (F : ℕ → W)

noncomputable def directionVectorSeries (i : Fin 2) : PowerSeries L :=
  PowerSeries.mk fun n => coord (F n) i

theorem directionVectorCoeff (n : ℕ) :
    signedRowCoeff n (directionVectorSeries coord F) = coord (F n) := by
  funext i
  exact PowerSeries.coeff_mk _ _

theorem directionVectorArithmetic (R : Fin 2 → PowerSeries L) (h g : PowerSeries L)
    (eq : ∀ n : ℕ, (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, coeff x.2 h • F x.1) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, coeff x.2 g • coord.symm (signedRowCoeff x.1 R)) :
    ∀ i, directionVectorSeries coord F i * h = R i * g := by
  intro i
  apply PowerSeries.ext
  intro n
  have hi := congrArg (fun y : W => coord y i) (eq n)
  simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    LinearEquiv.apply_symm_apply, signedRowCoeff] at hi
  simp only [coeff_mul, directionVectorSeries, coeff_mk]
  simpa only [mul_comm] using hi

#print axioms directionVectorCoeff
#print axioms directionVectorArithmetic
end Q484.Signed
