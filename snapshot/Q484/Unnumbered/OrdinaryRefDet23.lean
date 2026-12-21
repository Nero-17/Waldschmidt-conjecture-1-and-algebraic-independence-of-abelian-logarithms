import Q484.Unnumbered.OrdinaryDetSlopes23

namespace Q484.Unnumbered
open Matrix

theorem ordinaryRefDet23 {K : Type*} [Field K]
    (C G U : Matrix (Fin 2) (Fin 2) K)
    (basis : IsUnit U) (canonical : C * U = U * G)
    (p : K) (f : ℕ) (hf : 0 < f) (det : G.det = p ^ f)
    (ord : K → ℝ) (hp : ord p = 1) (power : ord (p ^ f) = (f : ℝ) * ord p) :
    C.det = p ^ f ∧ ord (p ^ f) / (f : ℝ) = 1 := by
  have he := congrArg Matrix.det canonical
  rw [Matrix.det_mul, Matrix.det_mul, det, mul_comm U.det] at he
  refine ⟨mul_right_cancel₀ ((Matrix.isUnit_iff_isUnit_det U).mp basis).ne_zero he, ?_⟩
  rw [power, hp, mul_one, div_self (by positivity : (f : ℝ) ≠ 0)]

theorem ordinaryRefRows23 {K : Type*} [Field K]
    (R₀ C G U : Matrix (Fin 2) (Fin 2) K) (a : Fin 2 → K)
    (rows : IsUnit R₀) (basis : IsUnit U) (canonical : C * U = U * G)
    (p : K) (f : ℕ) (hf : 0 < f) (det : G.det = p ^ f)
    (ord : K → ℝ) (hp : ord p = 1) (power : ord (p ^ f) = (f : ℝ) * ord p)
    (add : ord (a 0 * a 1) = ord (a 0) + ord (a 1))
    (unitRoot : ord (a 1) = 0)
    (first : R₀ 0 ᵥ* C = a 0 • R₀ 0)
    (second : R₀ 1 ᵥ* C = a 1 • R₀ 1) :
    ord (a 0) / (f : ℝ) = 1 ∧ Function.Injective a ∧ R₀ * C = diagonal a * R₀ := by
  obtain ⟨hc, hn⟩ := ordinaryRefDet23 C G U basis canonical p f hf det ord hp power
  exact ordinaryDetSlopes23 R₀ C a (fun x => ord x / (f : ℝ)) rows p f hc hn
    (by simp only [add, add_div]) (by simp only [unitRoot, zero_div]) first second

#print axioms ordinaryRefDet23
#print axioms ordinaryRefRows23
end Q484.Unnumbered
