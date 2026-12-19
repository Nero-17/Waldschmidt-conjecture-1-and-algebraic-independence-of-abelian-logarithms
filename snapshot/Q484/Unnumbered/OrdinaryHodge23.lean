import Q484.Unnumbered.OrdinaryRealN6

namespace Q484.Unnumbered
open Matrix MvPolynomial

/-- In the canonical lift basis, stability of the Hodge line is C 0 1 = 0.
Transport its first row through the same comparison used on the unit root. -/
theorem ordinaryHodgeFirst23 {K : Type*} [Field K]
    (Bp C F : Matrix (Fin 2) (Fin 2) K)
    (transport : C * Bp = Bp * F) (hodge : C 0 1 = 0) :
    (Bp 0) ᵥ* F = C 0 0 • Bp 0 := by
  funext j
  change (Bp * F) 0 j = C 0 0 * Bp 0 j
  rw [← transport, Matrix.mul_apply, Fin.sum_univ_two, hodge, zero_mul, add_zero]

theorem ordinaryHodge23 {K k : Type*} [Field K] [Field k] [Algebra k K]
    (c : K) (Bp C F : Matrix (Fin 2) (Fin 2) K)
    (detBp : Bp.det = 1) (transport : C * Bp = Bp * F)
    (hodge : C 0 1 = 0) (unitRoot : c * C 0 0 + C 1 0 = C 1 1 * c)
    (slope : K → ℝ) (hs : slope (C 0 0) ≠ slope (C 1 1))
    (weighted : ∀ (q : MvPolynomial (Fin 2 × Fin 2) k) (d : ℕ) (w : ℕ × ℕ),
      0 < d → q.IsHomogeneous d → IsWeightedHomogeneous ordinaryWeight q w →
      q ≠ 0 → aeval (fun s => (!![1,0;c,1] * Bp) s.1 s.2) q ≠ 0) :
    let R := !![1,0;c,1] * Bp
    (∀ i j, R i j ≠ 0) ∧
    AlgebraicIndependent k (fun i => R i 0 / R i 1) ∧
    (∀ i, (R i) ᵥ* F = C i i • R i) ∧
    (∀ (x : Fin 2 → K) (t : K), x ≠ 0 → x ᵥ* F = t • x →
      ∃ i, t = C i i ∧ ∃ b : K, b ≠ 0 ∧ x = b • R i ∧
        (∀ j, x j ≠ 0) ∧ x 0 / x 1 = R i 0 / R i 1) := by
  have cm : !![1,0;c,1] * C = diagonal (fun i => C i i) * !![1,0;c,1] := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [hodge, unitRoot]
  exact ordinaryRealN6 c Bp C F Bp 1 F detBp isUnit_one transport
    (by simp) (by simp) (fun i => C i i) slope hs cm weighted

#print axioms ordinaryHodgeFirst23
#print axioms ordinaryHodge23
end Q484.Unnumbered