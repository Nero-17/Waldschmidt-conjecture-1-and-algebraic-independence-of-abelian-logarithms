import Mathlib

namespace Q484.CrystalFull
open PowerSeries

set_option maxHeartbeats 900000 in
theorem jetInvariantSolve (F : Type*) [Field F] [CharZero F]
    {S : Type*} [CommRing S] [Algebra F S] (x y b c : S) :
    ∃ X Y B : PowerSeries S, constantCoeff X = x ∧ constantCoeff Y = y ∧
      constantCoeff B = b ∧ derivative X = Y ∧ derivative Y = 6*X^2-C c ∧
      derivative B = X := by
  classical
  let inv (n : ℕ) : S := algebraMap F S ((n : F)+1)⁻¹
  have cancel (n : ℕ) (a : S) : a * inv n * ((n : S)+1) = a := by
    have hn : (n : F)+1 ≠ 0 := by
      rw [← Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hi : inv n * ((n : S)+1) = 1 := by
      simpa [inv] using congrArg (algebraMap F S) (inv_mul_cancel₀ hn)
    rw [mul_assoc, hi, mul_one]
  let step : (n : ℕ) → ((m : ℕ) → m < n → S × S × S) → S × S × S
    | 0, _ => (x,y,b)
    | n+1, prev =>
      let u := fun j => if h : j < n+1 then (prev j h).1 else 0
      ((prev n (Nat.lt_succ_self n)).2.1 * inv n,
       (6 * (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, u p.1 * u p.2) - coeff n (C c)) * inv n,
       (prev n (Nat.lt_succ_self n)).1 * inv n)
  let a : ℕ → S × S × S := fun n => Nat.strongRecOn n step
  have recEq (n : ℕ) : a n = step n (fun j _ => a j) := by
    unfold a
    rw [Nat.strongRecOn_eq]
  have init : a 0 = (x,y,b) := recEq 0
  let X := PowerSeries.mk fun n => (a n).1
  let Y := PowerSeries.mk fun n => (a n).2.1
  let B := PowerSeries.mk fun n => (a n).2.2
  refine ⟨X,Y,B,?_,?_,?_,?_,?_,?_⟩
  · simp only [← coeff_zero_eq_constantCoeff_apply, X, coeff_mk, init]
  · simp only [← coeff_zero_eq_constantCoeff_apply, Y, coeff_mk, init]
  · simp only [← coeff_zero_eq_constantCoeff_apply, B, coeff_mk, init]
  · apply PowerSeries.ext
    intro n
    rw [coeff_derivative]
    simp only [X,Y,coeff_mk,recEq (n+1),step]
    exact cancel n _
  · apply PowerSeries.ext
    intro n
    rw [coeff_derivative,map_sub,show (6 : PowerSeries S) = C (6 : S) by rw [map_ofNat],
      coeff_C_mul, sq, coeff_mul]
    simp only [X,Y,coeff_mk,recEq (n+1),step]
    rw [cancel]
    congr 2
    apply Finset.sum_congr rfl
    intro p hp
    have h : p.1+p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    simp [show p.1 < n+1 by omega, show p.2 < n+1 by omega]
  · apply PowerSeries.ext
    intro n
    rw [coeff_derivative]
    simp only [B,X,coeff_mk,recEq (n+1),step]
    exact cancel n _

end Q484.CrystalFull
