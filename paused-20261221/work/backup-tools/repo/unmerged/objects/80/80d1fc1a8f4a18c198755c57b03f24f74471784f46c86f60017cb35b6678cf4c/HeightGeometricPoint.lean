import Q484.Geometry.Abelian
import Q484.AddChange.BaseChange

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.AddChange
noncomputable section
set_option backward.isDefEq.respectTransparency false

def heightGeometricEmbedding (K F : Type) [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] : F →ₐ[K] AlgebraicClosure K := by
  letI : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
  exact IsAlgClosed.lift

variable {K F : Type} [Field K] [Field F] [Algebra K F]
    (A : AbelianVariety K) (σ : F →ₐ[K] AlgebraicClosure K)

def heightGeometricPoint : A.pointsOver F →+ A.pointsOver (AlgebraicClosure K) :=
  restrictPoints A.variety (changeArrow σ)

theorem heightGeometricPoint_extend (P : A.points) :
    heightGeometricPoint A σ (A.extend F P) = A.extend (AlgebraicClosure K) P := by
  have hc : changeArrow σ ≫ fieldPointArrow K F = fieldPointArrow K (AlgebraicClosure K) := by
    apply Over.OverMorphism.ext
    exact Over.w (changeArrow σ)
  apply Additive.toMul.injective
  change changeArrow σ ≫ fieldPointArrow K F ≫ P.toMul =
    fieldPointArrow K (AlgebraicClosure K) ≫ P.toMul
  rw [← Category.assoc, hc]

theorem heightGeometricPoint_left (y : A.pointsOver F) :
    (heightGeometricPoint A σ y).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) =
      y.toMul.left (⊥ : PrimeSpectrum F) := by
  change y.toMul.left ((changeArrow σ).left (⊥ : PrimeSpectrum (AlgebraicClosure K))) = _
  exact congrArg y.toMul.left (Subsingleton.elim (α := PrimeSpectrum F) _ _)

end
end Q484.AddChange
