import Q484.SignedFull.DirectFinalJetManyIdeal
import Q484.Smooth.Principal
namespace Q484.Signed.Direct
open Q484.Crystal Q484.Mixed Q484.Local Q484.Readout Q484.PositiveSection NumberField
open Q484.HeightGrid Q484.Smooth Q484.JointCrystal Q484.Arch Q484.Tensor
noncomputable section
set_option maxHeartbeats 700000
variable {Y U Λ F : Type} [Field F] [NumberField F] [DecidableEq Y]

theorem finalScalarPolynomial_rational {I J V : Type} {n N r M : ℕ}
    (e : Fin n ≃ Col I J) (x : F) (hx : (N:F)*x ∈ (integralClosure ℤ F).toSubring)
    (hr : r ≤ M) (k : Fin n →₀ ℕ) :
    gridIdealClear (Ideal.span {((N^M : ℕ) : 𝓞 F)}) (finalScalarPolynomial V e x r k) := by
  let φ := algebraMap (𝓞 F) F
  let a : 𝓞 F := ⟨(N:F)*x,hx⟩
  let P : MvPowerSeries (Fin n) (𝓞 F) := (MvPowerSeries.C a +
    MvPowerSeries.C (N : 𝓞 F) * MvPowerSeries.X (e.symm .scalar)) ^ r
  have h : MvPowerSeries.map φ P = MvPowerSeries.C ((N:F)^r) * finalScalarSeries e x r := by
    have ha : φ a = (N:F)*x := rfl
    simp only [P, map_pow, map_add, map_mul, MvPowerSeries.map_C, MvPowerSeries.map_X,
      ha,map_natCast,finalScalarSeries,← mul_pow, mul_add]
  apply gridIdealClear.of_scalar
  apply idealClears_natCast
  have hint : (N:F)^r * MvPowerSeries.coeff k (finalScalarSeries e x r) ∈
      (integralClosure ℤ F).toSubring := by
    rw [← MvPowerSeries.coeff_C_mul, ← h, MvPowerSeries.coeff_map]
    exact (MvPowerSeries.coeff k P).property
  rw [Nat.cast_pow,← Nat.sub_add_cancel hr,pow_add,mul_assoc]
  exact Subring.mul_mem _ (Subring.pow_mem _ (Subring.natCast_mem _ _) _) hint

theorem finalScalarPrice (N M : ℕ) :
    normalizedLogNorm (Ideal.span {((N^M : ℕ) : 𝓞 F)}) = (M : ℝ) * Real.log N := by
  rw [normalizedLogNorm_natCast,Nat.cast_pow,Real.log_pow]

open MvPolynomial

