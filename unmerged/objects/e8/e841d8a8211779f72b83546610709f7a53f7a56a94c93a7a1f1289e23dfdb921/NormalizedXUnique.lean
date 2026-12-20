import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

namespace Q484.Height
open PowerSeries
noncomputable section
variable {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
private theorem first_coeff_prod (D F : PowerSeries K) (n : ℕ)
    (h : ∀ k < n, coeff k D = 0) :
    coeff n (D * F) = coeff n D * constantCoeff F := by
  rw [coeff_mul, Finset.sum_eq_single (n,0)]
  · simp
  · rintro ⟨i,j⟩ hij ne
    have e : i + j = n := Finset.mem_antidiagonal.mp hij
    have lt : i < n := by
      by_contra! hh
      exact ne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    simp [h i lt]
  · simp

omit [CharZero K] in
private theorem scaled_deriv_coeff (D : PowerSeries K) (n : ℕ) :
    coeff n (X * derivative D - 2 * D) = ((n : K) - 2) * coeff n D := by
  rw [map_sub, two_mul, map_add]
  cases n with
  | zero => simp <;> ring
  | succ n => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

theorem normalizedX_unique (g₂ g₃ : K) (A B : PowerSeries K)
    (a : constantCoeff A = 1) (b : constantCoeff B = 1)
    (hA : (X * derivative A - 2 * A)^2 = 4 * A^3 - C g₂ * X^4 * A - C g₃ * X^6)
    (hB : (X * derivative B - 2 * B)^2 = 4 * B^3 - C g₂ * X^4 * B - C g₃ * X^6) :
    A = B := by
  let D := A - B
  let F := (X * derivative A - 2 * A) + (X * derivative B - 2 * B)
  let G := 4 * (A^2 + A*B + B^2) - C g₂ * X^4
  have eq : (X * derivative D - 2 * D) * F = D * G := by
    unfold D F G
    rw [map_sub]
    linear_combination hA - hB
  have f : constantCoeff F = -4 := by simp [F,a,b] <;> ring
  have g : constantCoeff G = 12 := by simp [G,a,b] <;> ring
  suffices h : ∀ n, coeff n D = 0 by
    apply sub_eq_zero.mp
    exact PowerSeries.ext fun n => (h n).trans (map_zero _).symm
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he := congrArg (coeff n) eq
    rw [first_coeff_prod _ F n (fun k hk => by rw [scaled_deriv_coeff,ih k hk,mul_zero]),
      first_coeff_prod D G n ih, scaled_deriv_coeff, f,g] at he
    have hz : (4 * ((n : K) + 1)) * coeff n D = 0 := by linear_combination -he
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num)
      (by exact_mod_cast Nat.succ_ne_zero n))
end
end Q484.Height
