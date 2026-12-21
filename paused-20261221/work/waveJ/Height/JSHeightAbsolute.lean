import JQHeightAbsolute
import JMHeightQuadratic

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K} {n : ℕ}
    (e : A.variety.left ⟶ space (Fin n) K)
    (h : A.pointsOver (AlgebraicClosure K) → ℝ) (C : ℝ)
    (q : ∀ (m : ℕ) z, h (m • z) = (m : ℝ)^2 * h z)
    (bound : silvermanWitnessBound (A := A) e h C)

include q bound

theorem silverman_segre_normalized_bounds
    (m : ℕ) (hm : 0 < m) (z : A.pointsOver (AlgebraicClosure K)) (c d : Fin n)
    (hc : (m • z).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K c)
    (hd : (-(m • z)).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K d)
    {F : Type} [Field F] [NumberField F] [Algebra K F]
    (σ : F →ₐ[K] AlgebraicClosure K) (x : Fin n × Fin n → F)
    (hx : ∀ i j, σ (x (i,j) / x (c,d)) =
      pivotRatios e c (m • z) hc i * pivotRatios e d (-(m • z)) hd j) :
    |Height.logHeight x / Module.finrank ℚ F / (m : ℝ)^2 -
      (h z + h (-z))| ≤ 2 * C / (m : ℝ)^2 := by
  have hp : 0 < (m : ℝ)^2 := by positivity
  have estimate := silverman_segre_nsmul_representative e h C q bound m z c d hc hd σ x hx
  have eq : Height.logHeight x / Module.finrank ℚ F / (m : ℝ)^2 - (h z + h (-z)) =
      (Height.logHeight x / Module.finrank ℚ F - (m : ℝ)^2 * (h z + h (-z))) / (m : ℝ)^2 := by
    rw [sub_div, mul_div_cancel_left₀ _ hp.ne']
  rw [eq, abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right estimate hp.le
end Q484.AddChange
