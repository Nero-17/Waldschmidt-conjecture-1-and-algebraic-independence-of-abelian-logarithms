import JXNSevenPaper

namespace Q484.Curve
open Polynomial
variable {F K R : Type*} [Field F] [Field K] [Algebra F K] [CommRing R]

theorem n7_derivation_eval_constant_coeff (E : Derivation F K K)
    (f : R →+* K) (hf : ∀ a, E (f a) = 0) (u : K) (P : R[X]) :
    E (eval₂ f u P) = eval₂ f u (derivative P) * E u := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    rw [eval₂_add, map_add, hp, hq, map_add, eval₂_add, add_mul]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    induction n with
    | zero => simp [hf]
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, derivative_mul, derivative_X, mul_one,
        eval₂_add, eval₂_mul, eval₂_X, E.leibniz, ih]
      simp only [smul_eq_mul, eval₂_mul, eval₂_X]
      ring

theorem n7_derivation_simple_root (E : Derivation F K K)
    (f : R →+* K) (hf : ∀ a, E (f a) = 0) (u : K) (P : R[X])
    (hp : eval₂ f u P = 0) (hd : eval₂ f u (derivative P) ≠ 0) : E u = 0 := by
  have h := n7_derivation_eval_constant_coeff E f hf u P
  rw [hp, map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hd

theorem n7_derivation_finrank_of_simple_roots
    (D : Derivation F K K) (t : K) (ht : D t = 1)
    (f : R →+* K) (hf : ∀ E : Derivation F K K, E t = 0 → ∀ a, E (f a) = 0)
    (roots : ∀ u : K, ∃ P : R[X], eval₂ f u P = 0 ∧ eval₂ f u (derivative P) ≠ 0) :
    Module.finrank K (Derivation F K K) = 1 := by
  apply n7_derivation_finrank_one D t ht
  intro E he
  ext u
  obtain ⟨P, hp, hd⟩ := roots u
  exact n7_derivation_simple_root E f (hf E he) u P hp hd

theorem n7_derivation_simple_root_coeff (E : Derivation F K K)
    (u : K) (P : K[X]) (hc : ∀ i, E (P.coeff i) = 0)
    (hp : P.eval u = 0) (hd : (derivative P).eval u ≠ 0) : E u = 0 := by
  have hm (a : K) (ha : E a = 0) (n : ℕ) :
      E ((C a * X ^ n).eval u) = (derivative (C a * X ^ n)).eval u * E u := by
    induction n with
    | zero => simp [ha]
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, derivative_mul, derivative_X, mul_one,
        eval_add, eval_mul, eval_X, E.leibniz, ih]
      simp only [smul_eq_mul, eval_mul, eval_X]
      ring
  have he : E (P.eval u) = (derivative P).eval u * E u := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    conv_rhs => rw [P.as_sum_range_C_mul_X_pow]
    simp only [eval_finsetSum, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => hm _ (hc i) i)
  rw [hp, map_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hd

end Q484.Curve
