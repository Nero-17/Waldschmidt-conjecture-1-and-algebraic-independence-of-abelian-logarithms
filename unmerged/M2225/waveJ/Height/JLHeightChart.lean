import JKHeightSegre
import JKHeightExtension

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem segreChartHeight_independent
    {K F G : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Field G] [NumberField G] [Algebra K F] [Algebra K G]
    {A : AbelianVariety K} {n : ℕ} (e : A.variety.left ⟶ space (Fin n) K)
    (z : A.pointsOver (AlgebraicClosure K)) (a b c d : Fin n)
    (ha : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K a)
    (hb : (-z).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K b)
    (hc : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K c)
    (hd : (-z).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K d)
    (σ : F →ₐ[K] AlgebraicClosure K) (τ : G →ₐ[K] AlgebraicClosure K)
    (x : Fin n × Fin n → F) (y : Fin n × Fin n → G)
    (hx : ∀ i j, σ (x (i,j) / x (a,b)) =
      pivotRatios e a z ha i * pivotRatios e b (-z) hb j)
    (hy : ∀ i j, τ (y (i,j) / y (c,d)) =
      pivotRatios e c z hc i * pivotRatios e d (-z) hd j) :
    Height.logHeight x / Module.finrank ℚ F =
      Height.logHeight y / Module.finrank ℚ G := by
  have hp : x (a,b) ≠ 0 := by
    intro h
    have H := hx a b
    rw [h, zero_div, map_zero, pivotRatios_diag, pivotRatios_diag, one_mul] at H
    exact zero_ne_one H
  have hx0 : x ≠ 0 := fun h => hp (congrFun h (a,b))
  refine Q484.HeightExtension.projectiveHeight_proportional σ τ x y hx0
    (σ (x (a,b)) * (pivotRatios e a z ha c * pivotRatios e b (-z) hb d) *
      (τ (y (c,d)))⁻¹) ?_
  rintro ⟨i,j⟩
  have h := (hx i j).trans (segreChartTransition e z a b ha hb c d hc hd i j).symm
  rw [← hy i j, map_div₀, map_div₀] at h
  have hn := (map_eq_zero_iff σ σ.injective).not.mpr hp
  rw [(div_eq_iff hn).mp h, div_eq_mul_inv]
  ring

end Q484.AddChange
