import Q484.Crystal.ExceptionFourDescent
namespace Q484.Crystal
open Matrix
variable {K : Type} [Field K] [CharZero K]

theorem exceptionNeroSquareDescent (bar : K ≃+* K)
    (hb : ∀ a, bar (bar a) = a) (w : K) (hw : bar w = -w)
    (basis : ∀ x : K, ∃ r s : ℚ, x = (r : K) + (s : K)*w)
    (a b : K) (i j : Fin 2) :
    let P : Matrix (Fin 2) (Fin 2) K := !![a,bar a;b,bar b]
    ∃ r : ℚ, P.det^2 * (P⁻¹ 0 i * P⁻¹ 1 j + P⁻¹ 1 i * P⁻¹ 0 j) = (r : K) := by
  intro P
  have fixed (x : K) (hx : bar x = x) : ∃ r : ℚ, x = (r : K) := by
    obtain ⟨r,s,he⟩ := basis x
    refine ⟨r, ?_⟩
    rw [he, map_add, map_mul, map_ratCast, map_ratCast, hw] at hx
    rw [he]
    apply mul_left_cancel₀ (show (2 : K) ≠ 0 by norm_num)
    linear_combination -hx
  have rows : bar P.det = -P.det ∧
      (∀ l, bar (P⁻¹ 0 l) = P⁻¹ 1 l) ∧ (∀ l, bar (P⁻¹ 1 l) = P⁻¹ 0 l) :=
    exceptionFourBettiRows bar hb a b
  apply fixed
  simp only [map_mul, map_add, map_pow, rows.1, rows.2.1, rows.2.2]
  ring

theorem exceptionNeroSquareRead (P U X Y : Matrix (Fin 2) (Fin 2) K)
    (a b τ : K) (hp : P.det ≠ 0) (hu : U = P * !![a,0;0,b]) (ht : U.det = τ)
    (i j : Fin 2) :
    P.det^2 * ((P⁻¹ * (U * X)) 0 i * (P⁻¹ * (U * Y)) 1 j +
      (P⁻¹ * (U * X)) 1 i * (P⁻¹ * (U * Y)) 0 j) =
    P.det * τ * (X 0 i * Y 1 j + X 1 i * Y 0 j) := by
  have eq (T : Matrix (Fin 2) (Fin 2) K) :
      P⁻¹ * (U * T) = !![a,0;0,b] * T := by
    rw [hu, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hp), Matrix.one_mul]
  rw [eq X, eq Y, ← ht, hu, Matrix.det_mul, Matrix.det_fin_two (A := !![a,0;0,b])]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

#print axioms exceptionNeroSquareDescent
#print axioms exceptionNeroSquareRead
end Q484.Crystal
