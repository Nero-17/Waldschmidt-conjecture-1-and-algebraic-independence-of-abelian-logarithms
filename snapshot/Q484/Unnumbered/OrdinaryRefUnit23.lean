import Q484.Unnumbered20.OrdinaryRows

namespace Q484.Unnumbered
open Matrix

theorem ordinaryRefUnit23 {K : Type*} [Field K]
    (R Bp C F : Matrix (Fin 2) (Fin 2) K) (basis : IsUnit R) (period : IsUnit Bp)
    (a : Fin 2 → K) (cm : R * C = diagonal a * R)
    (transport : C * Bp = Bp * F) (slope : K → ℝ) (t : K)
    (fw : ((R * Bp) 1) ᵥ* F = t • (R * Bp) 1) (unitRoot : slope t = 0) :
    slope (a 1) = 0 := by
  have he : R * Bp * F = diagonal a * (R * Bp) := by
    rw [Matrix.mul_assoc, ← transport, ← Matrix.mul_assoc, cm, Matrix.mul_assoc]
  have row : ((R * Bp) 1) ᵥ* F = a 1 • (R * Bp) 1 := by
    funext j
    change (R * Bp * F) 1 j = a 1 * (R * Bp) 1 j
    rw [he, diagonal_mul]
  have nz : (R * Bp) 1 ≠ 0 := by
    intro hz
    have inv := Matrix.mul_nonsing_inv (R * Bp)
      ((Matrix.isUnit_iff_isUnit_det _).mp (basis.mul period))
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 1 1) inv
    change ((R * Bp) 1 ᵥ* (R * Bp)⁻¹) 1 = (1 : Matrix (Fin 2) (Fin 2) K) 1 1 at h
    rw [hz, zero_vecMul] at h
    simpa using h
  obtain ⟨j,hj⟩ : ∃ j, (R * Bp) 1 j ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  have h := congrFun (row.symm.trans fw) j
  change a 1 * (R * Bp) 1 j = t * (R * Bp) 1 j at h
  rw [mul_right_cancel₀ hj h, unitRoot]

#print axioms ordinaryRefUnit23
end Q484.Unnumbered
