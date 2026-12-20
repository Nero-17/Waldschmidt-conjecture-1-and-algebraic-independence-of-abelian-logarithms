import Q484.CrystalFull.TransportIntegralLineAction

namespace Q484.Crystal

theorem jK_frobenius_scalar_powers {R K : Type} [Field R] [Field K]
    (ι : R →+* K) (Φ : Matrix (Fin 2) (Fin 2) R)
    (P C : Matrix (Fin 2) (Fin 2) K) (det : C.det = 1)
    (transport : P * C = C * Φ.map ι) (n : ℕ) :
    C⁻¹ * P ^ n * C = (Φ ^ n).map ι ∧
      Commute (Φ.map ι) ((Φ ^ n).map ι) := by
  have powers : (Φ ^ n).map ι = (Φ.map ι) ^ n :=
    map_pow (ι.mapMatrix : Matrix (Fin 2) (Fin 2) R →+*
      Matrix (Fin 2) (Fin 2) K) Φ n
  rw [powers]
  clear powers
  refine ⟨?_, (Commute.refl _).pow_right n⟩
  have intertwine : P ^ n * C = C * (Φ.map ι) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Matrix.mul_assoc, transport, ← Matrix.mul_assoc, ih,
        Matrix.mul_assoc, pow_succ]
  rw [Matrix.mul_assoc, intertwine, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul C (by rw [det]; exact isUnit_one), Matrix.one_mul]

end Q484.Crystal
