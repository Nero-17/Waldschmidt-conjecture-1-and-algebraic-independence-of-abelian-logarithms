import Q484.HeightComplex.EllipticProduct
import Q484.HeightComplex.TaylorMass

namespace Q484.Height
open Q484.Smooth MvPolynomial
set_option maxHeartbeats 1600000

theorem hpUnrounded {σ I X : Type} [Fintype I] (P Y : MvPolynomial σ ℂ)
    (L : I → X → ℂ) (v : X → σ → ℂ) (M : ℕ)
    {D : ℕ} {H B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hL : ∀ i x, ‖L i x‖ ≤ B)
    (hpoly : ∀ i, ∃ p : MvPolynomial σ ℂ, p.totalDegree ≤ D ∧ simplexMass p ≤ H ∧
      ∀ x, ‖eval (v x) p - L i x‖ ≤ δ)
    (hp : ∀ x, 8 * ‖eval (v x) P‖ ≤ (M : ℝ)) :
    ∃ p : MvPolynomial σ ℂ,
      p.totalDegree ≤ Y.totalDegree + Fintype.card I * D + M * P.totalDegree ∧
      simplexMass p ≤ simplexMass Y * H^Fintype.card I *
        (((M : ℝ) + 1) * (max 1 (simplexMass P))^M) ∧
      ∀ x, ‖eval (v x) p - eval (v x) Y * (∏ i, L i x) * Complex.exp (eval (v x) P)‖ ≤
        ‖eval (v x) Y‖ * (B + δ)^Fintype.card I * ((1/2:ℝ)^M * 2) +
        ‖eval (v x) Y‖ * (Fintype.card I * δ * (B + δ)^Fintype.card I) *
          ‖Complex.exp (eval (v x) P)‖ := by
  obtain ⟨Q,hd,hm,he⟩ := hpEllipticProduct Y v L hB hδ hL hpoly
  refine ⟨Q * taylorExpPoly P M, (taylorExpPoly_degree P Q M).trans
    (Nat.add_le_add_right hd _), (simplexMass_mul _ _).trans
    (mul_le_mul hm (taylorExpPoly_mass P M) (simplexMass_nonneg _) ((simplexMass_nonneg _).trans hm)), ?_⟩
  intro x
  rw [map_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (eval (v x) Q * Complex.exp (eval (v x) P)) _).trans ?_
  rw [← mul_sub, ← sub_mul, norm_mul, norm_mul]
  exact add_le_add (mul_le_mul (he x).1 (taylorExpPoly_error P (v x) (hp x))
    (norm_nonneg _) ((norm_nonneg _).trans (he x).1))
    (mul_le_mul_of_nonneg_right (he x).2 (norm_nonneg _))

#print axioms hpUnrounded
end Q484.Height
