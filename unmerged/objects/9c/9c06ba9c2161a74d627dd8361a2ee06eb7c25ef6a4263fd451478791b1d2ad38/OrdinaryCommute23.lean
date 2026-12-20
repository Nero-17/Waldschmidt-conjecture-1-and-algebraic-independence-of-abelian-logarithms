import Q484.Unnumbered20.OrdinaryRows

namespace Q484.Unnumbered
open Matrix

theorem ordinaryCommute23 {K : Type*} [Field K]
    (R C T : Matrix (Fin 2) (Fin 2) K) (basis : IsUnit R)
    (b : Fin 2 → K) (distinct : Function.Injective b)
    (cm : R * T = diagonal b * R) (commute : C * T = T * C) :
    ∃ a : Fin 2 → K, R * C = diagonal a * R := by
  let A := R * C * R⁻¹
  have hA : A * R = R * C := by
    unfold A
    rw [Matrix.mul_assoc, nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).mp basis),
      Matrix.mul_one]
  have central : A * diagonal b = diagonal b * A := by
    apply basis.mul_left_inj.mp
    calc
      A * diagonal b * R = A * (R * T) := by rw [Matrix.mul_assoc, cm]
      _ = R * C * T := by rw [← Matrix.mul_assoc, hA]
      _ = R * T * C := by rw [Matrix.mul_assoc, commute, Matrix.mul_assoc]
      _ = diagonal b * A * R := by
        rw [cm, Matrix.mul_assoc, Matrix.mul_assoc, hA]
  have diag : A = diagonal (fun i => A i i) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp
    · have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M i j) central
      change (A * diagonal b) i j = (diagonal b * A) i j at hij
      rw [mul_diagonal, diagonal_mul, mul_comm (b i)] at hij
      simp only [Matrix.diagonal_apply, if_neg h]
      by_contra hn
      exact h (distinct (mul_left_cancel₀ hn hij).symm)
  exact ⟨fun i => A i i, hA.symm.trans (congrArg (fun M => M * R) diag)⟩

#print axioms ordinaryCommute23
end Q484.Unnumbered
