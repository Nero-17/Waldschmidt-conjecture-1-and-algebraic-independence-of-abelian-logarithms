import Mathlib
namespace Q484.Crystal

theorem exceptionNeroSquareDDet {d₀ : ℕ}
    (E : Fin 3 → Matrix (Fin d₀) (Fin 2) ℚ)
    (P : Fin 3 → Matrix (Fin 2) (Fin d₀) ℚ)
    (D : Matrix (Fin d₀) (Fin d₀) ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hD : ∀ i, D * (E i).map (Rat.castHom ℂ) = (E i).map (Rat.castHom ℂ) * U)
    (hn : U.det ≠ 0) (h : (∑ i, E i * P i) = 1) : D.det ≠ 0 := by
  let φ := Rat.castHom ℂ
  have idC : (∑ i, (E i).map φ * (P i).map φ) = 1 := by
    ext j k
    have e := congrArg (fun M : Matrix (Fin d₀) (Fin d₀) ℚ => φ (M j k)) h
    simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply,
      map_sum, map_mul, apply_ite φ, map_one, map_zero] using e
  let T := ∑ i, (E i).map φ * U⁻¹ * (P i).map φ
  have right : D * T = 1 := by
    unfold T
    rw [Finset.mul_sum, ← idC]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hD, Matrix.mul_assoc _ U U⁻¹,
      Matrix.mul_nonsing_inv U (isUnit_iff_ne_zero.mpr hn), Matrix.mul_one]
  intro hz
  have eq := congrArg Matrix.det right
  rw [Matrix.det_mul, hz, zero_mul, Matrix.det_one] at eq
  exact zero_ne_one eq

#print axioms exceptionNeroSquareDDet
end Q484.Crystal

