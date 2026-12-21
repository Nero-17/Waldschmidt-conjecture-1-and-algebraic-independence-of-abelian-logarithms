import Q484.Main.SurfaceWeierstrass
namespace Q484.Curve
theorem actual37_nonzero {K : Type} [Field K] (i : K) (hi : i ≠ 0)
    (P : Fin 3 → K) (hP : P ≠ 0) :
    (![-P 0, i * P 1, P 2] : Fin 3 → K) ≠ 0 := by
  intro h
  apply hP
  funext j
  fin_cases j
  · have h0 : -P 0 = 0 := congrFun h 0
    exact neg_eq_zero.mp h0
  · have h1 : i * P 1 = 0 := congrFun h 1
    exact (mul_eq_zero.mp h1).resolve_left hi
  · exact congrFun h 2

theorem actual37_rep_equiv {K : Type} [CommRing K] (i : K) (P Q : Fin 3 → K)
    (h : ∃ a : K, a ≠ 0 ∧ Q = a • P) :
    ∃ a : K, a ≠ 0 ∧ (![-Q 0, i * Q 1, Q 2] : Fin 3 → K) =
      a • (![-P 0, i * P 1, P 2] : Fin 3 → K) := by
  obtain ⟨a,ha,rfl⟩ := h
  refine ⟨a,ha,?_⟩
  funext j
  fin_cases j
  · change -(a * P 0) = a * (-P 0)
    rw [mul_neg]
  · exact mul_left_comm i a (P 1)
  · rfl
end Q484.Curve
