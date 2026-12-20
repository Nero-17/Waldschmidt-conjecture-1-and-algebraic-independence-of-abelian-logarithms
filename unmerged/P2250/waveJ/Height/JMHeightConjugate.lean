import JLHeightConjugate
import JLHeightChart

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem segreConjugateHeight_independent
    {K F G : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Field G] [NumberField G] [Algebra K F] [Algebra K G]
    {A : AbelianVariety K} {n : ℕ} (e : A.variety.left ⟶ space (Fin n) K)
    (z : A.pointsOver (AlgebraicClosure K))
    (ρ rho₂ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K) (a b c d : Fin n)
    (ha : (heightGeometricPoint A ρ z).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K a)
    (hb : (-(heightGeometricPoint A ρ z)).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K b)
    (hc : (heightGeometricPoint A rho₂ z).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K c)
    (hd : (-(heightGeometricPoint A rho₂ z)).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K d)
    (σ : F →ₐ[K] AlgebraicClosure K) (τ : G →ₐ[K] AlgebraicClosure K)
    (x : Fin n × Fin n → F) (y : Fin n × Fin n → G)
    (hx : ∀ i j, σ (x (i,j) / x (a,b)) =
      pivotRatios e a (heightGeometricPoint A ρ z) ha i *
      pivotRatios e b (-(heightGeometricPoint A ρ z)) hb j)
    (hy : ∀ i j, τ (y (i,j) / y (c,d)) =
      pivotRatios e c (heightGeometricPoint A rho₂ z) hc i *
      pivotRatios e d (-(heightGeometricPoint A rho₂ z)) hd j) :
    Height.logHeight x / Module.finrank ℚ F =
      Height.logHeight y / Module.finrank ℚ G := by
  have h₁ : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K a := by
    rw [← heightGeometricPoint_left A ρ z]
    exact ha
  have h₂ : (-z).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K b := by
    rw [← heightGeometricPoint_left A ρ (-z), map_neg]
    exact hb
  obtain ⟨T,hT,w,hw,h⟩ := segreChartConjugate e z a b h₁ h₂
  letI : NumberField T := hT
  obtain ⟨ha₁,hb₁,hρ⟩ := h ρ
  obtain ⟨ha₂,hb₂,hrho₂⟩ := h rho₂
  trans Height.logHeight w / Module.finrank ℚ T
  · refine segreChartHeight_independent e (heightGeometricPoint A ρ z) a b a b
      ha hb ha₁ hb₁ σ (ρ.comp T.val) x w hx ?_
    intro i j
    rw [hw, div_one]
    exact hρ i j
  · refine segreChartHeight_independent e (heightGeometricPoint A rho₂ z) a b c d
      ha₂ hb₂ hc hd (rho₂.comp T.val) τ w y ?_ hy
    intro i j
    rw [hw, div_one]
    exact hrho₂ i j

end Q484.AddChange
