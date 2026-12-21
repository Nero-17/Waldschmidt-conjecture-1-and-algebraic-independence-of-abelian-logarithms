import Mathlib

namespace Q484.N26

theorem trace_det_elimination {K : Type*} [CommRing K]
    (X : Matrix (Fin 2) (Fin 2) K) (T D : K) :
    (X.trace = T ∧ X.det = D) ↔
      (X 1 1 = T - X 0 0 ∧ X 0 1 * X 1 0 = X 0 0 * (T - X 0 0) - D) := by
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  constructor
  · rintro ⟨ht, hd⟩
    constructor
    · linear_combination ht
    · linear_combination X 0 0 * ht - hd
  · rintro ⟨ht, hd⟩
    constructor
    · linear_combination ht
    · linear_combination X 0 0 * ht - hd

theorem frobenius_chart {K : Type*} [Field K]
    (p count : ℕ) (a b : K) (hb : b ≠ 0) :
    ∃ X : Matrix (Fin 2) (Fin 2) K,
      X.trace = (p : K) + 1 - (count : K) ∧ X.det = (p : K) ∧ X 0 0 = a ∧ X 0 1 = b := by
  let T : K := (p : K) + 1 - (count : K)
  let X : Matrix (Fin 2) (Fin 2) K := !![a,b; (a * (T-a) - p) / b,T-a]
  have h : X.trace = T ∧ X.det = (p : K) := by
    apply (trace_det_elimination _ _ _).mpr
    refine ⟨rfl,?_⟩
    change b * ((a * (T-a) - p) / b) = a * (T-a) - p
    exact mul_div_cancel₀ _ hb
  exact ⟨X,h.1,h.2,rfl,rfl⟩

end Q484.N26
