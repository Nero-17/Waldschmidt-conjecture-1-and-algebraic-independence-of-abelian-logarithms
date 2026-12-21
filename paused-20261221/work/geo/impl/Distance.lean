import Q484.Corpet25.Model
import Q484.Refs25.GeometricAssembly
import Q484.Main.SectionOne
import Q484.HeightFull.ActionCDDivision
import Q484.Refs25.Periods
import Q484.Refs25.Torsion
import Q484.Refs25.Normalization
open NumberField
open Q484.Projection Q484.Projection.ProjectiveChart Q484.Division Q484.Local
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Spread Filter Topology
open scoped CategoryTheory.MonObj TensorProduct Classical
open Q484.Readout Q484.TangentBase MvPolynomial
namespace Q484.Refs25
open Q484.Main Q484.HeightFull
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology


open Q484.AddChange Q484.PositiveSection Q484.Mixed Q484.Tensor Q484.Spectral Q484.Arch
open CategoryTheory.Limits Q484.Rank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem GeometricSources.toClassicalReferencesOfReduction (r : GeometricSources) (reduction : corpetReduction)
    (characterBound : ∀ {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) {m : ℕ}
    (u : A.variety.left ⟶ space (Fin m) K) [IsClosedImmersion u]
    (i : Fin m) (q : poly K i →ₐ[K] Γ(A.variety.left,u ⁻¹ᵁ U K i)),
    Q484.ChartFull.characterSection84 E u i q)
    (ball : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F) :
    ClassicalReferences := by
  exact classicalReferences r.toSources (corpetModel_of_reduction reduction) characterBound ball

#print axioms GeometricSources.toClassicalReferencesOfReduction
end Q484.Refs25


