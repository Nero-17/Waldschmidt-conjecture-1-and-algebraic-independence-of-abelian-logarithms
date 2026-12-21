import Q484.Crystal.TraceZetaDerivative

namespace Q484.Crystal.NeroFirstCopy

variable {k K : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]

theorem firstVeluSlopeForm (D : Derivation k K K) (A B x y u v : K)
    (hx : y^2 = 4*x^3-A*x-B) (hu : v^2 = 4*u^3-A*u-B)
    (sep : x ≠ u) (dx : D x = y) (dy : D y = 6*x^2-A/2)
    (du : D u = 0) (dv : D v = 0) :
    D ((y-v)/(2*(x-u))) = x - (((y-v)/(2*(x-u)))^2 - x - u) := by
  rw [← trace_zeta_slope_derivative A B x y u v sep hx hu]
  have ne : 2*(x-u) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr sep)
  have e := congrArg D (div_mul_cancel₀ (y-v) ne)
  have t : D (2*(x-u)) = 2*y := by
    rw [two_mul, map_add, map_sub, dx, du, sub_zero, two_mul]
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, t, map_sub, dy, dv, sub_zero] at e
  apply (mul_left_cancel₀ ne)
  calc
    _ = 6*x^2-A/2 - (y-v)/(2*(x-u))*(2*y) := by linear_combination e
    _ = _ := by field_simp <;> ring

theorem firstVeluPullbackForm {H : Type*} [Fintype H] [Zero H] [DecidableEq H]
    (D : Derivation k K K) (A B x y a target : K) (u v translated : H → K)
    (ha : a ≠ 0) (da : D a = 0)
    (hx : y^2 = 4*x^3-A*x-B) (dx : D x = y) (dy : D y = 6*x^2-A/2)
    (hu : ∀ i, i ≠ 0 → v i ^ 2 = 4*u i ^ 3-A*u i-B)
    (sep : ∀ i, i ≠ 0 → x ≠ u i)
    (du : ∀ i, i ≠ 0 → D (u i) = 0) (dv : ∀ i, i ≠ 0 → D (v i) = 0)
    (origin : translated 0 = x)
    (add : ∀ i, i ≠ 0 → translated i = ((y-v i)/(2*(x-u i)))^2 - x - u i)
    (trace : target = ((∑ i, translated i) - ∑ i ∈ Finset.univ.erase (0 : H), u i) / a^2) :
    -target * a = (∑ i ∈ Finset.univ.erase (0 : H), u i) / a +
      (Fintype.card H : K) / a * (-x) +
      D ((∑ i ∈ Finset.univ.erase (0 : H), (y-v i)/(2*(x-u i))) / a) := by
  let s := Finset.univ.erase (0 : H)
  let b := ∑ i ∈ s, (y-v i)/(2*(x-u i))
  have db : D b = ∑ i, (x - translated i) := by
    unfold b s
    rw [map_sum, ← Finset.sum_erase_add _ (fun i => x - translated i) (Finset.mem_univ (0 : H)),
      origin, sub_self, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hn := (Finset.mem_erase.mp hi).1
    rw [add i hn]
    exact firstVeluSlopeForm D A B x y (u i) (v i) hx (hu i hn) (sep i hn)
      dx dy (du i hn) (dv i hn)
  have dq : D (b / a) = D b / a := by
    have e := congrArg D (div_mul_cancel₀ b ha)
    rw [D.leibniz, da, smul_zero, zero_add, smul_eq_mul] at e
    exact (eq_div_iff ha).mpr ((mul_comm _ _).trans e)
  rw [dq, db, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, trace]
  field_simp
  <;> ring

#print axioms firstVeluSlopeForm
#print axioms firstVeluPullbackForm
end Q484.Crystal.NeroFirstCopy
