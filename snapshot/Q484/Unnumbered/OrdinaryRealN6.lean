import Q484.Unnumbered20.OrdinaryRows

namespace Q484.Unnumbered
open Matrix MvPolynomial

theorem ordinaryRealN6 {K k : Type*} [Field K] [Field k] [Algebra k K]
    (c : K) (Bp C F U V G : Matrix (Fin 2) (Fin 2) K)
    (detBp : Bp.det = 1) (hV : IsUnit V)
    (canonical : C * U = U * G) (actual : F * V = V * G)
    (same : Bp * V = U)
    (a : Fin 2 → K) (slope : K → ℝ) (hs : slope (a 0) ≠ slope (a 1))
    (cm : !![1,0;c,1] * C = diagonal a * !![1,0;c,1])
    (weighted : ∀ (q : MvPolynomial (Fin 2 × Fin 2) k) (d : ℕ) (w : ℕ × ℕ),
      0 < d → q.IsHomogeneous d → IsWeightedHomogeneous ordinaryWeight q w →
      q ≠ 0 → aeval (fun s => (!![1,0;c,1] * Bp) s.1 s.2) q ≠ 0) :
    let R := !![1,0;c,1] * Bp
    (∀ i j, R i j ≠ 0) ∧
    AlgebraicIndependent k (fun i => R i 0 / R i 1) ∧
    (∀ i, (R i) ᵥ* F = a i • R i) ∧
    (∀ (x : Fin 2 → K) (t : K), x ≠ 0 → x ᵥ* F = t • x →
      ∃ i, t = a i ∧ ∃ b : K, b ≠ 0 ∧ x = b • R i ∧
        (∀ j, x j ≠ 0) ∧ x 0 / x 1 = R i 0 / R i 1) := by
  have transport : C * Bp = Bp * F := by
    apply hV.mul_left_inj.mp
    rw [Matrix.mul_assoc, same, canonical, Matrix.mul_assoc, actual,
      ← Matrix.mul_assoc, same]
  have distinct : Function.Injective a := by
    have h : a 0 ≠ a 1 := fun e => hs (congrArg slope e)
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h, h.symm]
  have basis : IsUnit (!![1,0;c,1] : Matrix (Fin 2) (Fin 2) K) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp [Matrix.det_fin_two]
  have period : IsUnit Bp := (Matrix.isUnit_iff_isUnit_det Bp).mpr
    (detBp.symm ▸ isUnit_one)
  obtain ⟨nz, ai, eig, classify⟩ :=
    ordinary_eigenrows _ Bp C F basis period a distinct cm transport weighted
  refine ⟨nz, ai, eig, ?_⟩
  intro x t hx he
  obtain ⟨i, hi, b, hb⟩ := classify x t hx he
  have hn : b ≠ 0 := by
    intro h
    exact hx (by rw [hb, h, zero_smul])
  refine ⟨i, hi, b, hn, hb, ?_, ?_⟩
  · intro j
    rw [hb, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero hn (nz i j)
  · rw [hb, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_div_mul_left _ _ hn

#print axioms ordinaryRealN6
end Q484.Unnumbered
