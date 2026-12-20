import Q484.Projection.SymmetricHeight
import Q484.HeightProductFormula
import Q484.HeightPivotChange
import Q484.HeightGeometricPoint
import Q484.HeightPivotMap

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [NumberField K]

/-- The comparison at a geometric point uses one affine chart.  The absolute
logarithmic projective height is evaluated in a field of definition of its
normalized coordinates. -/
def GeometricSymmetricHeight (A : AbelianVariety K) : Prop :=
  ∃ (n : ℕ) (e : A.variety.left ⟶ space (Fin n) K),
    IsClosedImmersion e ∧ e ≫ projection (Fin n) K = A.variety.hom ∧
    ∃ (h : A.pointsOver (AlgebraicClosure K) → ℝ) (C : ℝ),
      (∀ (m : ℕ) z, h (m • z) = (m : ℝ)^2 * h z) ∧
      ∀ z : A.pointsOver (AlgebraicClosure K), ∃ (b : Fin n)
        (hz : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K b),
        ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
          (σ : F →ₐ[K] AlgebraicClosure K) (x : Fin n → F),
          (∀ i, σ (x i) = pivotRatios e b z hz i) →
          |Height.logHeight x / Module.finrank ℚ F - h z| ≤ C

theorem GeometricSymmetricHeight.symmetric {A : AbelianVariety K}
    (src : GeometricSymmetricHeight A) : SymmetricHeight A := by
  obtain ⟨n,e,closed,proj,h,C,quad,comparison⟩ := src
  let H := fun (F : Type) [Field F] [NumberField F] [Algebra K F] (y : A.pointsOver F) =>
    h (heightGeometricPoint A (heightGeometricEmbedding K F) y)
  refine ⟨n,e,closed,proj,H,C,?_⟩
  intro F _ _ _
  refine ⟨?_,?_,?_⟩
  · intro m y
    simp only [H, map_nsmul, quad]
  · intro P
    simp only [H, heightGeometricPoint_extend]
  intro y a ha
  let σ := heightGeometricEmbedding K F
  let z := heightGeometricPoint A σ y
  obtain ⟨b,hz,bound⟩ := comparison z
  have hb : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K b := by
    rw [← heightGeometricPoint_left A σ y]
    exact hz
  have hx := bound F σ (pivotRatios e b y hb) (fun i =>
    (pivotRatios_map e b σ y z rfl hb hz i).symm)
  have eq := affineHeight_eq_of_smul (pivotRatios e b y hb) (pivotRatios e a y ha)
    b a (pivotRatios_diag e b y hb) (pivotRatios_diag e a y ha)
    (pivotRatios e a y ha b) (pivotRatios_ne_zero e a b y ha hb)
    (fun i => (pivotRatios_change e a b y ha hb i).symm)
  rw [← eq, affineHeight_eq_of_one_coord _ b (pivotRatios_diag e b y hb)]
  exact hx

#print axioms GeometricSymmetricHeight.symmetric
end Q484.AddChange
