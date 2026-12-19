import Q484.HeightComplex.Family
import Q484.HeightComplex.FamilyBits
import Q484.Smooth.SimplexMass

namespace Q484.Height
open Q484.Smooth MvPolynomial
set_option maxHeartbeats 1400000

theorem hpRounded {σ ι X F : Type} [Fintype σ] [Field F]
    (ρ : F →+* ℂ) (i : F) (hi : ρ i = Complex.I) (bits : ℕ)
    (p : ι → MvPolynomial σ ℂ) (v : X → σ → ℂ) (f : ι → X → ℂ)
    {d : ℕ} {H W E : ℝ} (hW : 1 ≤ W) (hv : ∀ x j, ‖v x j‖ ≤ W)
    (hd : ∀ u, (p u).totalDegree ≤ d)
    (hm : ∀ u, simplexMass (p u) + 2 / (2 : ℝ)^bits ≤ Real.exp H)
    (he : ∀ u x, ‖eval (v x) (p u) - f u x‖ ≤ E) :
    ∃ q : ι → MvPolynomial σ F, (∀ u, (q u).totalDegree ≤ d) ∧
      (∀ u e, ∃ a b : ℤ, (2:F)^bits * (q u).coeff e = (a:F) + (b:F) * i) ∧
      (∀ (ψ : F →+* ℂ) u e, ‖ψ ((q u).coeff e)‖ ≤ Real.exp H) ∧
      ∀ u x, ‖eval (v x) (MvPolynomial.map ρ (q u)) - f u x‖ ≤
        2 / (2 : ℝ)^bits * (((d : ℝ) + 1)^Fintype.card σ * W^d) + E := by
  obtain ⟨q,hq⟩ := gaussianDyadic_polynomial_family ρ i hi bits p
  refine ⟨q, fun u => (hq u).2.1.trans (hd u), fun u => (hq u).2.2.1, ?_, ?_⟩
  · intro ψ u e
    have h := simplexMass_partial (p u) {e}
    rw [Finset.sum_singleton] at h
    exact ((hq u).2.2.2.2.1 ψ e).trans ((add_le_add h le_rfl).trans (hm u))
  · intro u x
    refine (norm_sub_le_norm_sub_add_norm_sub _ (eval (v x) (p u)) _).trans
      (add_le_add ?_ (he u x))
    exact ((hq u).2.2.2.2.2.2.2 (v x)).trans (mul_le_mul_of_nonneg_left
      (family_mass (p u) (v x) (hd u) hW (hv x)) (by positivity))

#print axioms hpRounded
end Q484.Height
