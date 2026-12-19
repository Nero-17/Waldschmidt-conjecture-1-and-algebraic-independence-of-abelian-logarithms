import Q484.Arch.Taylor
import Q484.QuantFull.SourceApproxRow

namespace Q484.Height
open MvPolynomial Q484.CompareFull Q484.ChartPhysical Q484.Mixed Q484.Readout Q484.Main
open Q484.FourierCut Q484.Arch Q484.Smooth Q484.QuantTheta
open scoped Classical Matrix
noncomputable section

variable {σ : Type} {M d J m N : ℕ}

/-- Truncate the combined additive and vector exponent in the chart generators. -/
def taylorExpPoly (P : MvPolynomial σ ℂ) (M : ℕ) : MvPolynomial σ ℂ :=
  ∑ k ∈ Finset.range M, P ^ k * C (k.factorial : ℂ)⁻¹

theorem taylorExpPoly_degree (P Q : MvPolynomial σ ℂ) (M : ℕ) :
    (Q * taylorExpPoly P M).totalDegree ≤ Q.totalDegree + M * P.totalDegree := by
  refine (totalDegree_mul _ _).trans (Nat.add_le_add_left ?_ _)
  unfold taylorExpPoly
  refine totalDegree_finsetSum_le fun k hk => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, add_zero]
  exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_right _ (Finset.mem_range.mp hk).le)

theorem taylorExpPoly_error (P : MvPolynomial σ ℂ) (v : σ → ℂ)
    (h : 8 * ‖eval v P‖ ≤ (M : ℝ)) :
    ‖eval v (taylorExpPoly P M) - Complex.exp (eval v P)‖ ≤ (1 / 2 : ℝ)^M * 2 := by
  rw [norm_sub_rev]
  simpa only [taylorExpPoly, map_sum, map_mul, map_pow, eval_C, div_eq_mul_inv] using
    expTaylor_error (eval v P) M h

/-- Separate the rounding error, the exponential tail and the elliptic approximation
error. The last error is measured after multiplication by the exact exponential. -/
theorem taylorChart_error (P Q : MvPolynomial σ ℂ) (v : σ → ℂ) (f g : ℂ)
    {r H u : ℝ} (h : 8 * ‖eval v P‖ ≤ (M : ℝ)) (hq : ‖eval v Q‖ ≤ H)
    (hr : ‖f - eval v (Q * taylorExpPoly P M)‖ ≤ r)
    (hu : ‖eval v Q * Complex.exp (eval v P) - g‖ ≤ u) :
    ‖f - g‖ ≤ r + H * ((1 / 2 : ℝ)^M * 2) + u := by
  refine (norm_sub_le_norm_sub_add_norm_sub f (eval v Q * Complex.exp (eval v P)) g).trans
    (add_le_add ?_ hu)
  refine (norm_sub_le_norm_sub_add_norm_sub f (eval v (Q * taylorExpPoly P M)) _).trans
    (add_le_add hr ?_)
  rw [map_mul, ← mul_sub, norm_mul]
  exact mul_le_mul hq (taylorExpPoly_error P v h) (norm_nonneg _) ((norm_nonneg _).trans hq)

end
end Q484.Height
