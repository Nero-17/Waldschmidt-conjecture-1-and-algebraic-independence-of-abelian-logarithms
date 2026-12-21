import Q484.HeightGeometricSymmetric
import Q484.HeightJointField
import Q484.HeightExtension

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [NumberField K]

theorem affineHeight_common_field {F G I : Type} [Fintype I]
    [Field F] [NumberField F] [Field G] [NumberField G] [Algebra K F] [Algebra K G]
    (σ : F →ₐ[K] AlgebraicClosure K) (τ : G →ₐ[K] AlgebraicClosure K)
    (x : I → F) (y : I → G) (he : ∀ i, σ (x i) = τ (y i)) :
    affineHeight x = affineHeight y := by
  obtain ⟨T,fieldT,nfT,algT,f,g,h⟩ := heightJointField σ τ
  have compare {M : Type} [Field M] [NumberField M] [Algebra K M]
      (u : M →ₐ[K] T) (v : I → M) :
      affineHeight (fun i => u (v i)) = affineHeight v := by
    letI : Algebra M T := u.toRingHom.toAlgebra
    change affineHeight (fun i => algebraMap M T (v i)) = affineHeight v
    exact Q484.HeightExtension.abscissaBaseChange (F := M) (K := T) v
  have hxy : (fun i => f (x i)) = (fun i => g (y i)) := funext fun i => h _ _ (he i)
  calc
    affineHeight x = affineHeight (fun i => f (x i)) := (compare f x).symm
    _ = affineHeight (fun i => g (y i)) := by rw [hxy]
    _ = affineHeight y := compare g y

/-- A single geometric canonical height.  For each geometric point the
comparison is required only for one homogeneous representative in one
number field.  The constant is independent of the point. -/
def SilvermanGeometric (A : AbelianVariety K) : Prop :=
  ∃ (n : ℕ) (e : A.variety.left ⟶ space (Fin n) K),
    IsClosedImmersion e ∧ e ≫ projection (Fin n) K = A.variety.hom ∧
    ∃ (h : A.pointsOver (AlgebraicClosure K) → ℝ) (C : ℝ),
      (∀ (m : ℕ) z, h (m • z) = (m : ℝ)^2 * h z) ∧
      ∀ z : A.pointsOver (AlgebraicClosure K), ∃ (b : Fin n)
        (hz : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K b)
        (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra K F)
        (σ : F →ₐ[K] AlgebraicClosure K) (x : Fin n → F),
        x b ≠ 0 ∧ (∀ i, σ (x i / x b) = pivotRatios e b z hz i) ∧
        |Height.logHeight x / Module.finrank ℚ F - h z| ≤ C

theorem SilvermanGeometric.symmetric {A : AbelianVariety K}
    (src : SilvermanGeometric A) : SymmetricHeight A := by
  apply GeometricSymmetricHeight.symmetric
  obtain ⟨n,e,closed,proj,h,C,quad,comparison⟩ := src
  refine ⟨n,e,closed,proj,h,C,quad,?_⟩
  intro z
  obtain ⟨b,hz,F,fieldF,nfF,algF,σ,x,hb,hx,bound⟩ := comparison z
  refine ⟨b,hz,?_⟩
  intro G _ _ _ τ y hy
  have hyb : y b = 1 := by
    apply τ.injective
    change τ (y b) = τ 1
    rw [hy b, pivotRatios_diag, map_one]
  let u := fun i => x i / x b
  have hub : u b = 1 := div_self hb
  have hu : u = (x b)⁻¹ • x := by
    funext i
    change x i / x b = (x b)⁻¹ * x i
    rw [div_eq_mul_inv, mul_comm]
  have he := affineHeight_common_field σ τ u y (fun i => (hx i).trans (hy i).symm)
  rw [affineHeight_eq_of_one_coord u b hub, affineHeight_eq_of_one_coord y b hyb,
    hu, Height.logHeight_smul_eq_logHeight x (inv_ne_zero hb)] at he
  rw [← he]
  exact bound

#print axioms SilvermanGeometric.symmetric
end Q484.AddChange

