import JKHeightExtension
import JHeightField

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {K : Type} [Field K] [NumberField K]

theorem absoluteChartHeight_unique {A : AbelianVariety K} {n : ℕ}
    (e : A.variety.left ⟶ space (Fin n) K)
    (z : A.pointsOver (AlgebraicClosure K)) (b : Fin n)
    (hb : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K b) :
    ∃! a : ℝ, ∀ (j : Fin n)
      (hj : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K j)
      (F : Type) [Field F] [NumberField F] [Algebra K F]
      (σ : F →ₐ[K] AlgebraicClosure K) (x : Fin n → F),
      (∀ i, σ (x i) = pivotRatios e j z hj i) →
      Height.logHeight x / Module.finrank ℚ F = a := by
  obtain ⟨T,hT,y,hy⟩ := heightCoordinatesField (pivotRatios e b z hb)
  letI : NumberField T := hT
  refine ⟨Height.logHeight y / Module.finrank ℚ T, ?_, ?_⟩
  · intro j hj F _ _ _ σ x hx
    have hne : x ≠ 0 := by
      intro he
      have h := hx j
      rw [he, Pi.zero_apply, map_zero, pivotRatios_diag] at h
      exact zero_ne_one h
    apply Q484.HeightExtension.projectiveHeight_proportional σ T.val x y hne
      (pivotRatios e j z hj b)
    intro i
    rw [hx, hy, pivotRatios_change e j b z hj hb i]
  · intro a ha
    exact (ha b hb T T.val y hy).symm

end Q484.AddChange
