import Q484.Unnumbered.OrdinaryCommute23
import Q484.Unnumbered.OrdinaryDetSlopes23
import Q484.Unnumbered.OrdinaryUnit23

namespace Q484.Unnumbered
open Matrix MvPolynomial

theorem ordinaryJoin23 {K k : Type*} [Field K] [Field k] [Algebra k K]
    (c : K) (Bp C F T : Matrix (Fin 2) (Fin 2) K)
    (detBp : Bp.det = 1) (transport : C * Bp = Bp * F)
    (b : Fin 2 → K) (distinct : Function.Injective b)
    (cm : !![1,0;c,1] * T = diagonal b * !![1,0;c,1]) (commute : C * T = T * C)
    (p : K) (f : ℕ) (det : C.det = p ^ f)
    (slope : K → ℝ) (normalized : slope (p ^ f) = 1)
    (add : slope (C 0 0 * C 1 1) = slope (C 0 0) + slope (C 1 1))
    (zero : slope (C 1 1) = 0)
    (weighted : ∀ (q : MvPolynomial (Fin 2 × Fin 2) k) (d : ℕ) (w : ℕ × ℕ),
      0 < d → q.IsHomogeneous d → IsWeightedHomogeneous ordinaryWeight q w →
      q ≠ 0 → aeval (fun s => (!![1,0;c,1] * Bp) s.1 s.2) q ≠ 0) :
    let R := !![1,0;c,1] * Bp
    (∀ i j, R i j ≠ 0) ∧
    AlgebraicIndependent k (fun i => R i 0 / R i 1) ∧
    (∀ i, (R i) ᵥ* F = C i i • R i) ∧
    (∀ (x : Fin 2 → K) (t : K), x ≠ 0 → x ᵥ* F = t • x →
      ∃ i, t = C i i ∧ ∃ d : K, x = d • R i) ∧
    (∀ (x : Fin 2 → K) (t : K), x ≠ 0 → x ᵥ* F = t • x → slope t = 0 →
      t = C 1 1 ∧ ∃ d : K, d ≠ 0 ∧ x = d • R 1 ∧
        (∀ j, x j ≠ 0) ∧ x 0 / x 1 = R 1 0 / R 1 1) := by
  let R₀ : Matrix (Fin 2) (Fin 2) K := !![1,0;c,1]
  have basis : IsUnit R₀ := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp [R₀, Matrix.det_fin_two]
  obtain ⟨a, ha⟩ := ordinaryCommute23 R₀ C T basis b distinct cm commute
  have entry (i j : Fin 2) : (R₀ * C) i j = a i * R₀ i j := by
    rw [ha, diagonal_mul]
  have h00 : C 0 0 = a 0 := by
    simpa [R₀, Matrix.mul_apply, Fin.sum_univ_two] using entry 0 0
  have h01 : C 0 1 = 0 := by
    simpa [R₀, Matrix.mul_apply, Fin.sum_univ_two] using entry 0 1
  have h11 : C 1 1 = a 1 := by
    simpa [R₀, Matrix.mul_apply, Fin.sum_univ_two, h01] using entry 1 1
  have hrow (i : Fin 2) : R₀ i ᵥ* C = C i i • R₀ i := by
    have hi : C i i = a i := by fin_cases i <;> [exact h00; exact h11]
    rw [hi]
    funext j
    exact entry i j
  obtain ⟨one, inj, diag⟩ := ordinaryDetSlopes23 R₀ C (fun i => C i i) slope basis p f
    det normalized add zero (hrow 0) (hrow 1)
  have period := (Matrix.isUnit_iff_isUnit_det Bp).mpr (detBp.symm ▸ isUnit_one)
  obtain ⟨nz, ai, eig, cls⟩ := ordinary_eigenrows (k := k) R₀ Bp C F basis period
    (fun i => C i i) inj diag transport weighted
  have positive : 0 < slope (C 0 0) := lt_of_lt_of_eq zero_lt_one one.symm
  exact ⟨nz, ai, eig, cls, (ordinaryUnit23 (k := k) c Bp C F detBp transport
    (fun i => C i i) slope positive zero diag weighted).2.2.2⟩

#print axioms ordinaryJoin23
end Q484.Unnumbered
