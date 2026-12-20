import Mathlib

namespace Q484.HeightDisk
open PowerSeries
variable {K : Type*} [Field K] [CharZero K]

theorem weightedLinear (A B U V : PowerSeries K)
    (hA : coeff 1 A = 0) (hB : coeff 1 B = 0)
    (hU : coeff 1 U = 0) (hV : coeff 1 V = 0)
    (hne : constantCoeff A ≠ constantCoeff U) :
    coeff 1 ((B-V)*(A-U)⁻¹) = 0 := by
  have hd : constantCoeff (A-U) ≠ 0 := by rw [map_sub]; exact sub_ne_zero.mpr hne
  have hi : ((B-V)*(A-U)⁻¹)*(A-U) = B-V := by
    rw [mul_assoc,mul_comm (A-U)⁻¹,PowerSeries.mul_inv_cancel _ hd,mul_one]
  have h : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0,1),(1,0)} := by
    ext ⟨a,b⟩
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    omega
  apply (mul_eq_zero.mp _).resolve_right hd
  have he := congrArg (coeff 1) hi
  rw [coeff_mul,h] at he
  simpa [coeff_zero_eq_constantCoeff_apply,hA,hB,hU,hV] using he

theorem weightedLinear_unique (P : PowerSeries K) (h1 : coeff 1 P = 0)
    (he : X * derivative P - P = 0) : P = 0 := by
  ext n
  rw [map_zero]
  have h := congrArg (coeff n) (sub_eq_zero.mp he)
  cases n with
  | zero => simpa [coeff_zero_eq_constantCoeff_apply] using h.symm
  | succ n =>
    rw [coeff_succ_X_mul,coeff_derivative] at h
    by_cases hn : n = 0
    · subst n
      exact h1
    have hz : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
    apply (mul_eq_zero.mp _).resolve_right hz
    simp only [Nat.cast_add_one] at h
    linear_combination h

#print axioms weightedLinear
#print axioms weightedLinear_unique
end Q484.HeightDisk
