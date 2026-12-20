import Q484.Unnumbered20.OrdinaryRows

namespace Q484.Unnumbered
open Matrix MvPolynomial
variable {K k : Type*} [Field K] [Field k] [Algebra k K]

theorem ordinary_from_pure_columns (c : K) (Bp C F : Matrix (Fin 2) (Fin 2) K)
    (detBp : Bp.det = 1)
    (a : Fin 2 → K) (separate : a 0 ≠ a 1)
    (cm : (!![1, 0; c, 1] : Matrix (Fin 2) (Fin 2) K) * C = diagonal a * (!![1, 0; c, 1] : Matrix (Fin 2) (Fin 2) K)) (comparison : F * Bp⁻¹ = Bp⁻¹ * C)
    (weighted : ∀ (q : MvPolynomial (Fin 2 × Fin 2) k) (d : ℕ) (w : ℕ × ℕ),
      0 < d → q.IsHomogeneous d → IsWeightedHomogeneous ordinaryWeight q w →
      q ≠ 0 → aeval (fun s => ((!![1, 0; c, 1] : Matrix (Fin 2) (Fin 2) K) * Bp) s.1 s.2) q ≠ 0) :
    (∀ i j, ((!![1, 0; c, 1] : Matrix (Fin 2) (Fin 2) K) * Bp) i j ≠ 0) ∧
    AlgebraicIndependent k (fun i => ((!![1, 0; c, 1] : Matrix (Fin 2) (Fin 2) K) * Bp) i 0 / ((!![1, 0; c, 1] : Matrix (Fin 2) (Fin 2) K) * Bp) i 1) ∧
    (∀ i, (((!![1, 0; c, 1] : Matrix (Fin 2) (Fin 2) K) * Bp) i) ᵥ* F = a i • ((!![1, 0; c, 1] : Matrix (Fin 2) (Fin 2) K) * Bp) i) ∧
    (∀ (x : Fin 2 → K) (t : K), x ≠ 0 → x ᵥ* F = t • x →
      ∃ i, t = a i ∧ ∃ scalar : K, x = scalar • ((!![1, 0; c, 1] : Matrix (Fin 2) (Fin 2) K) * Bp) i) := by
  have basis : IsUnit (!![1, 0; c, 1] : Matrix (Fin 2) (Fin 2) K) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp [Matrix.det_fin_two]
  have hd : IsUnit Bp.det := by rw [detBp]; exact isUnit_one
  have distinct : Function.Injective a := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact (separate hij).elim | exact (separate hij.symm).elim
  have transport : C * Bp = Bp * F := by
    have h := congrArg (fun X => Bp * X * Bp) comparison
    simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv Bp hd, one_mul] at h
    rw [Matrix.mul_assoc (Bp * F), Matrix.nonsing_inv_mul Bp hd, mul_one] at h
    exact h.symm
  exact ordinary_eigenrows _ Bp C F basis ((Matrix.isUnit_iff_isUnit_det Bp).mpr hd)
    a distinct cm transport weighted

end Q484.Unnumbered

