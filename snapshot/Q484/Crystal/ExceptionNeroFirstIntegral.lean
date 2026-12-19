import Mathlib

namespace Q484.Crystal.NeroFirstCopy

theorem firstIntegral {F : Type} [Field F] (σ : F →+* ℂ)
    (A : Matrix (Fin 2) (Fin 2) F) (B : Matrix (Fin 2) (Fin 2) ℚ)
    (Ω Ω' : Matrix (Fin 2) (Fin 2) ℂ) (δ : ℂ) (hd : δ ≠ 0)
    (h : Ω.det = δ) (h' : Ω'.det = δ) (hb : B.det = 1)
    (period : A.map σ * Ω = Ω' * B.map (Rat.castHom ℂ)) : A.det = 1 := by
  have ha : (A.map σ).det = σ A.det := (σ.map_det A).symm
  have hB : (B.map (Rat.castHom ℂ)).det = 1 :=
    ((Rat.castHom ℂ).map_det B).symm.trans ((congrArg (Rat.castHom ℂ) hb).trans (map_one _))
  have eq := congrArg Matrix.det period
  rw [Matrix.det_mul, Matrix.det_mul, ha, h, h', hB, mul_one] at eq
  apply σ.injective
  rw [map_one]
  exact mul_right_cancel₀ hd (eq.trans (one_mul δ).symm)

#print axioms firstIntegral
end Q484.Crystal.NeroFirstCopy
