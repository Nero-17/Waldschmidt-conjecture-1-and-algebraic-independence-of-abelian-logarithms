import Q484.HeightSilvermanGeometric

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj

namespace Q484.AddChange

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem segreTransposeHeight {F I : Type} [Field F] [NumberField F] [Fintype I]
    (x : I × I → F) :
    Height.logHeight (x ∘ Prod.swap) / Module.finrank ℚ F =
      Height.logHeight x / Module.finrank ℚ F := by
  have h : Height.logHeight (x ∘ Prod.swap) = Height.logHeight x := by
    apply le_antisymm
    · exact Height.logHeight_comp_le (Prod.swap : I × I → I × I) x
    · have e : (x ∘ Prod.swap) ∘ Prod.swap = x := by
        funext p
        cases p
        rfl
      have rev := Height.logHeight_comp_le (Prod.swap : I × I → I × I) (x ∘ Prod.swap)
      rw [e] at rev
      exact rev
  rw [h]

theorem segrePivotTranspose {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] {A : AbelianVariety K} {n : ℕ}
    (e : A.variety.left ⟶ space (Fin n) K)
    (z : A.pointsOver (AlgebraicClosure K)) (a b : Fin n)
    (ha : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K a)
    (hb : (-z).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K b)
    (σ : F →ₐ[K] AlgebraicClosure K) (x : Fin n × Fin n → F)
    (hx : ∀ i j, σ (x (i,j)) = pivotRatios e a z ha i * pivotRatios e b (-z) hb j) :
    (x ∘ Prod.swap) (b,a) = 1 ∧
    (∀ i j, σ ((x ∘ Prod.swap) (i,j)) =
      pivotRatios e b (-z) hb i * pivotRatios e a z ha j) ∧
    Height.logHeight (x ∘ Prod.swap) / Module.finrank ℚ F =
      Height.logHeight x / Module.finrank ℚ F := by
  refine ⟨?_, ?_, segreTransposeHeight x⟩
  · change x (a,b) = 1
    apply σ.injective
    change σ (x (a,b)) = σ 1
    rw [hx, pivotRatios_diag, pivotRatios_diag, one_mul, map_one]
  · intro i j
    exact (hx j i).trans (mul_comm _ _)

end Q484.AddChange
