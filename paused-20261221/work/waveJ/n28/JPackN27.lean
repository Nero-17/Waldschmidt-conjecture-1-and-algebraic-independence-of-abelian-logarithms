import JPackU24
import Q484.Crystal.KatzAssembly
namespace Q484.Unnumbered
open Matrix MvPolynomial
variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem ordinary_katz_of_chosen_row [CharZero k] [CharZero K]
    (R₀ Bp C : Matrix (Fin 2) (Fin 2) K)
    (basis : IsUnit R₀) (period : IsUnit Bp)
    (a : Fin 2 → K) (distinct : Function.Injective a)
    (cm : R₀ * C = diagonal a * R₀)
    (weighted : ∀ (q : MvPolynomial (Fin 2 × Fin 2) k)
        (d : ℕ) (w : ℕ × ℕ),
        0 < d → q.IsHomogeneous d →
        IsWeightedHomogeneous ordinaryWeight q w → q ≠ 0 →
        aeval (fun s => (R₀ * Bp) s.1 s.2) q ≠ 0)
    (x : Fin 2 → K) (hx : x ≠ 0) (he : x ᵥ* (Bp⁻¹ * C * Bp) = a 0 • x)
    (value : K) (hv : 12 * (x 0 / x 1) = value) :
    x 1 ≠ 0 ∧ Transcendental ℚ value := by
  obtain ⟨hn,i,hi,hr⟩ :=
    ordinary_eigenrow_ratio R₀ Bp C basis period a distinct cm weighted x (a 0) hx he
  have h0 : (0 : Fin 2) = i := distinct hi
  subst i
  rw [hr] at hv
  have h := (ordinary_transport_ratios R₀ Bp C basis period a distinct cm weighted).1
  have hq : AlgebraicIndependent ℚ (fun j => (R₀ * Bp) j 0 / (R₀ * Bp) j 1) :=
    h.restrictScalars (algebraMap ℚ k).injective
  exact ⟨hn,Q484.Crystal.katz_transcendental (hq.transcendental 0) hv⟩

end Q484.Unnumbered
