import Q484.Crystal.ExceptionNeroFirstVeluPullbackForm

namespace Q484.Crystal.NeroFirstCopy

theorem specialN7PullOmega23 {k K T : Type*} [Field k] [Field K] [CharZero K]
    [Field T] [Algebra k T] [Algebra k K]
    {H : Type*} [Fintype H] [Zero H] [DecidableEq H]
    (D : Derivation k K K) (pull : T →ₐ[k] K) (X Y : T)
    (A B x y a : K) (u v tx ty : H → K)
    (ha : a ≠ 0) (da : D a = 0)
    (hx : y^2 = 4*x^3-A*x-B) (dx : D x = y) (dy : D y = 6*x^2-A/2)
    (hu : ∀ i, i ≠ 0 → v i ^ 2 = 4*u i ^ 3-A*u i-B)
    (sep : ∀ i, i ≠ 0 → x ≠ u i)
    (du : ∀ i, i ≠ 0 → D (u i) = 0) (dv : ∀ i, i ≠ 0 → D (v i) = 0)
    (ox : tx 0 = x) (oy : ty 0 = y)
    (ax : ∀ i, i ≠ 0 → tx i = ((y-v i)/(2*(x-u i)))^2 - x - u i)
    (ay : ∀ i, i ≠ 0 → ty i = 2*((y-v i)/(2*(x-u i)))*(x-tx i)-y)
    (px : pull X * a^2 = (∑ i, tx i) - ∑ i ∈ Finset.univ.erase (0 : H), u i)
    (py : pull Y * a^3 = ∑ i, ty i) :
    D (pull X) = a * pull Y := by
  have term (i : H) : D (tx i) = ty i := by
    by_cases hi : i = 0
    · subst i
      rw [ox, oy, dx]
    have slope := firstVeluSlopeForm D A B x y (u i) (v i) hx (hu i hi)
      (sep i hi) dx dy (du i hi) (dv i hi)
    rw [ay i hi, ax i hi, map_sub, map_sub, pow_two, D.leibniz,
      smul_eq_mul, smul_eq_mul, slope, dx, du i hi]
    ring
  have dc : D (∑ i ∈ Finset.univ.erase (0 : H), u i) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i hi => du i (Finset.mem_erase.mp hi).1
  have ds : D (a^2) = 0 := by
    rw [pow_two, D.leibniz, da, smul_zero, add_zero]
  have h := congrArg D px
  rw [D.leibniz, ds, smul_zero, zero_add, smul_eq_mul, map_sub, dc,
    sub_zero, map_sum, Finset.sum_congr rfl (fun i _ => term i), ← py] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 ha)
  rw [h]
  ring

#print axioms specialN7PullOmega23
end Q484.Crystal.NeroFirstCopy
