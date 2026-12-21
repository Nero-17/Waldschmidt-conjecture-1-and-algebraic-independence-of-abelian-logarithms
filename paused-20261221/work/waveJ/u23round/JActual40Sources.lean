import Q484.Refs25.Torsion
import Q484.Rank.ProjectedActual
import Q484.Main.SourceIntroduction25

namespace Q484.Main
open Q484.Rank Q484.Geometry Q484.Spectral Q484.Tensor Q484.OneEquation
open Q484.Projection Q484.Projection.ProjectiveChart Q484.Division Q484.Local
open CategoryTheory AlgebraicGeometry Q484.Spread Filter Topology
open scoped CategoryTheory.MonObj TensorProduct Classical
open Q484.Readout Q484.TangentBase MvPolynomial Q484.Refs25 CategoryTheory.Limits
open Q484.AddChange Q484.PositiveSection Q484.Mixed Q484.Arch
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
open Module
attribute [local instance] AbelianVariety.ambientTopology

theorem actual40_intrinsic_from_sources (r : Q484.Refs25.Sources) (distance : corpetModel)
    (characterBound : ∀ {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
      {A : AbelianVariety K} (E : VectorExtension A) {m : ℕ}
      (u : A.variety.left ⟶ space (Fin m) K) [IsClosedImmersion u]
      (i : Fin m) (q : poly K i →ₐ[K] Γ(A.variety.left,u ⁻¹ᵁ U K i)),
      Q484.ChartFull.characterSection84 E u i q)
    (ball : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (plane : atgComplexFlat25) :
    ∀ (A : AbelianVariety ℚ) [Module.Finite ℤ A.points], d11ClosedSimple A →
      (∀ (P : AbelianVariety ℚ)
        (π : powerIndex A (AlgebraicClosure ℚ) → (P.variety ⟶ A.variety)),
        (∀ i, IsMonHom (π i)) →
        IsLimit (Fan.mk (f := fun _ : powerIndex A (AlgebraicClosure ℚ) => A.variety) P.variety π) →
        MilneSections25 P) →
      ∀ p : ℕ, ∀ [Fact p.Prime],
        ∃ (n : ℕ) (D : A.parameters (Fin n)), A.goodParameters D ∧
          ∃ log : A.pointsOver ℚ_[p] →+ (Fin n → ℚ_[p]),
            A.normalizedLog p D (log.comp (A.extend ℚ_[p])) ∧
            ∀ (Γ : AddSubgroup A.points) (U : Submodule ℚ (lieSpace A.variety A.origin)),
              finrank ℚ_[p] ((Submodule.span ℚ_[p] (Set.range (fun x : Γ =>
                log (A.extend ℚ_[p] x.val)))).map
                  (rationalSubspace ℚ_[p] (U.map (parameterDifferential A D))).mkQ) =
                min (finrank ℤ Γ) (finrank ℚ (lieSpace A.variety A.origin) - finrank ℚ U) := by
  intro A hfinite hs hm p hp
  exact waldschmidtAllSubgroups.intrinsic_projection p A
    ((sourceIntroduction25 r distance characterBound ball extension comparison boundary plane).2.2.2
      A hs hm p)
end Q484.Main
