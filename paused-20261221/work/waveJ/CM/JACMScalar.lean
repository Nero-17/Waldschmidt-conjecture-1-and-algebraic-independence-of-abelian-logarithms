import JACMUnit

namespace Q484.JointCrystal
open PowerSeries

variable {K : Type*} [Field K] [CharZero K]

-- For zero constant term only powers through n contribute in degree n.
noncomputable def cmScalarExp (L : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun n =>
    ∑ j ∈ Finset.range (n + 1), coeff n (L ^ j) / (j.factorial : K)

theorem cmScalarExp_coeff (L : PowerSeries K) (hL : constantCoeff L = 0)
    (n : ℕ) :
    coeff n (cmScalarExp L) =
      ∑ j ∈ Finset.range (n + 2), coeff n (L ^ j) / (j.factorial : K) := by
  have hz : coeff n (L ^ (n + 1)) = 0 := by
    obtain ⟨A, hA⟩ := PowerSeries.X_dvd_iff.mpr hL
    have vanish (k : ℕ) (B : PowerSeries K) : coeff k (X ^ (k+1) * B) = 0 := by
      induction k with
      | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
      | succ k ih =>
        rw [pow_succ' X (k+1), mul_assoc, PowerSeries.coeff_succ_X_mul]
        exact ih
    rw [hA, mul_pow]
    exact vanish n _
  rw [cmScalarExp, PowerSeries.coeff_mk, Finset.sum_range_succ _ (n + 1), hz,
    zero_div, add_zero]

theorem cmHpScalar_from_exp (S L : PowerSeries K)
    (hs : coeff 1 (X * S) = 1) (hL : constantCoeff L = 0) :
    ∃ u : (PowerSeries K)ˣ,
      constantCoeff (u : PowerSeries K) = 1 ∧
      constantCoeff (↑(u⁻¹) : PowerSeries K) = 1 ∧
      (X * cmScalarExp L) * (u : PowerSeries K) = X * S ∧
      (X * S) * (↑(u⁻¹) : PowerSeries K) = X * cmScalarExp L ∧
      ∀ v : PowerSeries K, (X * cmScalarExp L) * v = X * S → v = ↑u := by
  apply cmHpScalar_unit
  · simpa [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff] using hs
  · have h := cmScalarExp_coeff L hL 0
    simpa [Finset.sum_range_succ, PowerSeries.coeff_zero_eq_constantCoeff, hL] using h

end Q484.JointCrystal
