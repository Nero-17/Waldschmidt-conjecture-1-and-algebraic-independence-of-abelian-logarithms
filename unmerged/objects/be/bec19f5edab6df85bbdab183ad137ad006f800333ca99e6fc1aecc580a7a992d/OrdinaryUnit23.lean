import Q484.Unnumbered.OrdinaryRealN6

namespace Q484.Unnumbered
open Matrix MvPolynomial

theorem ordinaryUnit23 {K k : Type*} [Field K] [Field k] [Algebra k K]
    (c : K) (Bp C F : Matrix (Fin 2) (Fin 2) K)
    (detBp : Bp.det = 1) (transport : C * Bp = Bp * F)
    (a : Fin 2 → K) (slope : K → ℝ)
    (positive : 0 < slope (a 0)) (unitRoot : slope (a 1) = 0)
    (cm : !![1,0;c,1] * C = diagonal a * !![1,0;c,1])
    (weighted : ∀ (q : MvPolynomial (Fin 2 × Fin 2) k) (d : ℕ) (w : ℕ × ℕ),
      0 < d → q.IsHomogeneous d → IsWeightedHomogeneous ordinaryWeight q w →
      q ≠ 0 → aeval (fun s => (!![1,0;c,1] * Bp) s.1 s.2) q ≠ 0) :
    let R := !![1,0;c,1] * Bp
    (∀ i j, R i j ≠ 0) ∧
    AlgebraicIndependent k (fun i => R i 0 / R i 1) ∧
    (R 1) ᵥ* F = a 1 • R 1 ∧
    (∀ (x : Fin 2 → K) (t : K), x ≠ 0 → x ᵥ* F = t • x → slope t = 0 →
      t = a 1 ∧ ∃ b : K, b ≠ 0 ∧ x = b • R 1 ∧
        (∀ j, x j ≠ 0) ∧ x 0 / x 1 = R 1 0 / R 1 1) := by
  have hs : slope (a 0) ≠ slope (a 1) := by rw [unitRoot]; exact ne_of_gt positive
  obtain ⟨nz,ai,eig,cls⟩ := ordinaryRealN6 (k := k) c Bp C F Bp 1 F
    detBp isUnit_one transport (by simp) (by simp) a slope hs cm weighted
  refine ⟨nz,ai,eig 1,?_⟩
  intro x t hx he ht
  obtain ⟨i,hi,h⟩ := cls x t hx he
  fin_cases i
  · exact False.elim ((ne_of_gt positive) ((congrArg slope hi).symm.trans ht))
  · exact ⟨hi,h⟩

#print axioms ordinaryUnit23
end Q484.Unnumbered
