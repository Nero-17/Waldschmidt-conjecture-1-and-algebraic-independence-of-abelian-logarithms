import Q484.Projection.ProjectiveChart
import Q484.Geometry.Abelian
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart MvPolynomial
open AlgebraicGeometry.Scheme.IdealSheafData
attribute [local instance] MvPolynomial.weightedGradedAlgebra
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] (a b : K)
def vectorCubicForm : MvPolynomial (Fin 3) K :=
  X 1 ^ 2 * X 2 - X 0 ^ 3 - C a * X 0 * X 2 ^ 2 - C b * X 2 ^ 3

def vectorCubicSet : TopologicalSpace.Closeds (space (Fin 3) K) :=
  ⟨(↑(Proj.basicOpen (grading (Fin 3) K) (vectorCubicForm a b)) : Set _)ᶜ,
    (Proj.basicOpen (grading (Fin 3) K) (vectorCubicForm a b)).isOpen.isClosed_compl⟩

abbrev vectorCubicIdeal := vanishingIdeal (vectorCubicSet a b)
abbrev vectorCubic := Over.mk ((vectorCubicIdeal a b).subschemeι ≫ projection (Fin 3) K)
abbrev vectorCubicEmbedding : (vectorCubic a b).left ⟶ space (Fin 3) K :=
  (vectorCubicIdeal a b).subschemeι

theorem vectorCubicClosed :
    IsClosedImmersion (vectorCubicEmbedding a b) ∧
    vectorCubicEmbedding a b ≫ projection (Fin 3) K = (vectorCubic a b).hom ∧
    Set.range (vectorCubicEmbedding a b) = ↑(vectorCubicSet a b) ∧
    AlgebraicGeometry.IsReduced (vectorCubic a b).left := by
  refine ⟨inferInstanceAs (IsClosedImmersion (vectorCubicIdeal a b).subschemeι),
    rfl,(vectorCubicIdeal a b).range_subschemeι,?_⟩
  let W := vectorCubicSet a b
  change AlgebraicGeometry.IsReduced (vanishingIdeal W).subscheme
  rw [AlgebraicGeometry.IsReduced.iff_of_openCover _ (vanishingIdeal W).subschemeCover.openCover]
  intro U
  change (space (Fin 3) K).affineOpens at U
  change AlgebraicGeometry.IsReduced (Spec (.of (Γ(space (Fin 3) K, U.1) ⧸ (vanishingIdeal W).ideal U)))
  apply (AlgebraicGeometry.affine_isReduced_iff _).mpr
  apply (Ideal.isRadical_iff_quotient_reduced _).mp
  rw [vanishingIdeal_ideal]
  exact PrimeSpectrum.isRadical_vanishingIdeal _

#print axioms vectorCubicClosed
end
end Q484.HeightFull
