import Q484.Refs25.Torsion
import Q484.Refs25.IsogenyDegree
import Q484.Main.CharacterIntroduction25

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

theorem characterRankAllPowerDegreeMW (r : Q484.Refs25.Sources) (distance : corpetModel)
    (cutoff : ∀ {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
      {A : AbelianVariety K} (E : VectorExtension A) {m : ℕ}
      (u : A.variety.left ⟶ space (Fin m) K) [IsClosedImmersion u]
      (i : Fin m) (q : poly K i →ₐ[K] Γ(A.variety.left,u ⁻¹ᵁ U K i)),
      Q484.ChartFull.characterCutoff84 E u i q)
    (ball : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (plane : atgComplexFlat25)
    :
    allPlacesUniversalLogarithm ∧ allPlacesAbelianLogarithm ∧
    (∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
      (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
      [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L],
      Dense {z : L | IsAlgebraic ℚ_[p] z} →
      ∀ (B : AbelianVariety K) (E : VectorExtension B), E.universal →
        basisLogarithmsAt K p L B E) ∧
    ∀ (A : AbelianVariety ℚ), d11ClosedSimple A → AddGroup.FG A.points →
    (∀ (P : AbelianVariety ℚ)
      (π : powerIndex A (AlgebraicClosure ℚ) → (P.variety ⟶ A.variety)),
      (∀ i, IsMonHom (π i)) →
      IsLimit (Fan.mk (f := fun _ : powerIndex A (AlgebraicClosure ℚ) => A.variety) P.variety π) →
      MilneDegreeSections25 P) →
    ∀ p : ℕ, ∀ [Fact p.Prime], waldschmidtAllSubgroups p A := by
  obtain ⟨hu, ha, hb, hr⟩ :=
    characterIntroduction25 r distance cutoff ball extension comparison boundary plane
  refine ⟨hu, ha, hb, ?_⟩
  intro A simple mw powers
  letI : Module.Finite ℤ A.points := Module.Finite.iff_addGroup_fg.mpr mw
  exact hr A simple (fun P π hom prod =>
    d11MilneSectionsOfDegree25 P (powers P π hom prod))

end Q484.Main


