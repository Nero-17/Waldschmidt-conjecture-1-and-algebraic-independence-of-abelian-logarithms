import JActualU24
namespace Q484.Unnumbered
open Matrix MvPolynomial
variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem ordinary_transport_ratios
    (R₀ Bp C : Matrix (Fin 2) (Fin 2) K)
    (basis : IsUnit R₀) (period : IsUnit Bp)
    (a : Fin 2 → K) (distinct : Function.Injective a)
    (cm : R₀ * C = diagonal a * R₀)
    (weighted : ∀ (q : MvPolynomial (Fin 2 × Fin 2) k)
        (d : ℕ) (w : ℕ × ℕ),
        0 < d → q.IsHomogeneous d →
        IsWeightedHomogeneous ordinaryWeight q w → q ≠ 0 →
        aeval (fun s => (R₀ * Bp) s.1 s.2) q ≠ 0)
    : AlgebraicIndependent k (fun i => (R₀ * Bp) i 0 / (R₀ * Bp) i 1) ∧
      ∀ i, ((R₀ * Bp) i) ᵥ* (Bp⁻¹ * C * Bp) = a i • (R₀ * Bp) i := by
  have transport : C * Bp = Bp * (Bp⁻¹ * C * Bp) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv Bp ((Matrix.isUnit_iff_isUnit_det Bp).mp period), one_mul]
  obtain ⟨_, hi, he, _⟩ :=
    ordinary_eigenrows R₀ Bp C (Bp⁻¹ * C * Bp)
      basis period a distinct cm transport weighted
  exact ⟨hi,he⟩
end Q484.Unnumbered
