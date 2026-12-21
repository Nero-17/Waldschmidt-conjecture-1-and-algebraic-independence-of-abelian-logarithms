import Q484.Unnumbered20.OrdinaryRows

namespace Q484.Unnumbered
open Matrix MvPolynomial
variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem ordinary_eigenrow_ratio
    (R₀ Bp C : Matrix (Fin 2) (Fin 2) K)
    (basis : IsUnit R₀) (period : IsUnit Bp)
    (a : Fin 2 → K) (distinct : Function.Injective a)
    (cm : R₀ * C = diagonal a * R₀)
    (weighted : ∀ (q : MvPolynomial (Fin 2 × Fin 2) k)
        (d : ℕ) (w : ℕ × ℕ),
        0 < d → q.IsHomogeneous d →
        IsWeightedHomogeneous ordinaryWeight q w → q ≠ 0 →
        aeval (fun s => (R₀ * Bp) s.1 s.2) q ≠ 0)
    (x : Fin 2 → K) (t : K) (hx : x ≠ 0)
    (he : x ᵥ* (Bp⁻¹ * C * Bp) = t • x) :
    x 1 ≠ 0 ∧ ∃ i, t = a i ∧ x 0 / x 1 = (R₀ * Bp) i 0 / (R₀ * Bp) i 1 := by
  have transport : C * Bp = Bp * (Bp⁻¹ * C * Bp) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv Bp ((Matrix.isUnit_iff_isUnit_det Bp).mp period), one_mul]
  obtain ⟨entries, _, _, classify⟩ :=
    ordinary_eigenrows R₀ Bp C (Bp⁻¹ * C * Bp)
      basis period a distinct cm transport weighted
  obtain ⟨i, ht, c, hxc⟩ := classify x t hx he
  have hc : c ≠ 0 := by
    intro hz
    apply hx
    rw [hxc, hz, zero_smul]
  have hcoord (j : Fin 2) : x j = c * (R₀ * Bp) i j := by
    rw [hxc]
    rfl
  constructor
  · rw [hcoord]
    exact mul_ne_zero hc (entries i 1)
  · refine ⟨i, ht, ?_⟩
    rw [hcoord 0, hcoord 1]
    exact mul_div_mul_left _ _ hc

end Q484.Unnumbered
