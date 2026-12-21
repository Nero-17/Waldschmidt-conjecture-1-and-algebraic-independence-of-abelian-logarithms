import JACMScalar
import JACMSeriesBridge

namespace Q484.JointCrystal
open PowerSeries
variable {K : Type*} [Field K] [CharZero K]

private theorem cmExpCut (L : PowerSeries K) (hL : constantCoeff L = 0)
    (k n : ℕ) (hk : k ≤ n) :
    coeff k (cmScalarExp L) =
      ∑ j ∈ Finset.range (n + 1), coeff k (L ^ j) / (j.factorial : K) := by
  rw [cmScalarExp, coeff_mk]
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hk))
  intro j _ hj
  have hj' : k < j := by simp only [Finset.mem_range] at hj; omega
  obtain ⟨A, hA⟩ := PowerSeries.X_dvd_iff.mpr hL
  have hz (i : ℕ) (B : PowerSeries K) : coeff i (X ^ (i + 1) * B) = 0 := by
    induction i with
    | zero => simp [coeff_zero_eq_constantCoeff]
    | succ i ih =>
      rw [pow_succ' X (i + 1), mul_assoc, coeff_succ_X_mul]
      exact ih
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ j from hj')
  rw [hA, mul_pow, hm, pow_add X, mul_assoc, hz, zero_div]

private theorem cmExpPower (L : PowerSeries K) (j : ℕ) :
    derivative (L ^ (j + 1)) = C ((j : K) + 1) * (derivative L * L ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ L (j + 1), Derivation.leibniz, ih]
    simp only [smul_eq_mul, Nat.cast_succ, map_add, map_one, pow_succ]
    ring

theorem cmScalarExp_derivative (L : PowerSeries K) (hL : constantCoeff L = 0) :
    derivative (cmScalarExp L) = derivative L * cmScalarExp L := by
  ext n
  have step (j : ℕ) :
      coeff (n + 1) (L ^ (j + 1)) / ((j + 1).factorial : K) * ((n : K) + 1) =
        coeff n (derivative L * L ^ j) / (j.factorial : K) := by
    have hp := congrArg (coeff n) (cmExpPower L j)
    rw [coeff_derivative, coeff_C_mul] at hp
    have hp' : coeff (n + 1) (L ^ (j + 1)) * ((n : K) + 1) =
        ((j : K) + 1) * coeff n (derivative L * L ^ j) := by
      simpa only [Nat.cast_succ, mul_comm] using hp
    have hj : (j : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, div_mul_eq_mul_div, hp',
      mul_div_mul_left _ _ hj]
  have lhs : coeff n (derivative (cmScalarExp L)) =
      ∑ j ∈ Finset.range (n + 1), coeff n (derivative L * L ^ j) / (j.factorial : K) := by
    rw [coeff_derivative, cmScalarExp, coeff_mk, Finset.sum_range_succ']
    simp only [pow_zero, coeff_one, Nat.succ_ne_zero, if_false, zero_div, add_zero,
      Nat.cast_succ]
    have hs : (∑ j ∈ Finset.range (n + 1),
        coeff (n + 1) (L ^ (j + 1)) / ((j + 1).factorial : K) * ((n : K) + 1)) =
        ∑ j ∈ Finset.range (n + 1), coeff n (derivative L * L ^ j) / (j.factorial : K) :=
      Finset.sum_congr rfl (fun j _ => step j)
    simpa only [Finset.sum_mul, Finset.mul_sum, mul_comm, Nat.cast_succ] using hs
  rw [lhs, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [cmExpCut L hL (n - i) n (Nat.sub_le _ _), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_div_assoc _ _ _

theorem cmHpScalarExp_three (a : ℕ → K) (L : PowerSeries K) (b x y : K)
    (ha : a 0 = 1) (hL : constantCoeff L = 0)
    (hb : coeff 0 (derivative L) = -b) (hx : coeff 1 (derivative L) = -x)
    (hy : coeff 2 (derivative L) = -y / 2) :
    cmHpCauchy a (fun i => coeff i (cmScalarExp L)) 0 = 1 ∧
    cmHpCauchy a (fun i => coeff i (cmScalarExp L)) 1 = a 1 - b ∧
    cmHpCauchy a (fun i => coeff i (cmScalarExp L)) 2 =
      a 2 - b * a 1 + (b^2 - x) / 2 ∧
    cmHpCauchy a (fun i => coeff i (cmScalarExp L)) 3 =
      a 3 - b * a 2 + a 1 * (b^2 - x) / 2 + (-b^3 + 3*b*x - y) / 6 := by
  exact cmHpODE_three a (derivative L) (cmScalarExp L) b x y ha
    (by rw [cmScalarExp, coeff_mk]; simp)
    hb hx hy (cmScalarExp_derivative L hL)

end Q484.JointCrystal
