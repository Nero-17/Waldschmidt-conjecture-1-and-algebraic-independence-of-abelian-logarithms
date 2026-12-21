import Mathlib

namespace Q484.Crystal
open Matrix

theorem n22_trace_zero_det {A : Type*} [CommRing A]
    (d : A → A) (ev : A →+* A)
    (sub : ∀ x y, d (x - y) = d x - d y)
    (prod : ∀ x y, d (x * y) = d x * y + x * d y)
    (constant : ∀ x, d x = 0 → x = ev x)
    (P M : Matrix (Fin 2) (Fin 2) A)
    (h : P.map d = M * P)
    (tr : M 0 0 + M 1 1 = 0)
    (init : P.map ev = 1) :
    P.det = 1 := by
  have entries (i j : Fin 2) :
      d (P i j) = M i 0 * P 0 j + M i 1 * P 1 j := by
    simpa only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two] using
      congrFun (congrFun h i) j
  have dz : d P.det = 0 := by
    rw [Matrix.det_fin_two, sub, prod, prod, entries, entries, entries, entries]
    linear_combination (P 0 0 * P 1 1 - P 0 1 * P 1 0) * tr
  have e : ev P.det = (P.map ev).det := by
    simp only [Matrix.det_fin_two, Matrix.map_apply, map_sub, map_mul]
  exact (constant _ dz).trans (e.trans (by rw [init, Matrix.det_one]))

end Q484.Crystal
