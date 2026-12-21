import JResumeMilneJoint
import JResumeMilneATG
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

theorem actualMilnePowerInclusions (r : Q484.Refs25.Sources) (distance : corpetModel)
    (cutoff : ∀ {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
      {A : AbelianVariety K} (E : VectorExtension A) {m : ℕ}
      (u : A.variety.left ⟶ space (Fin m) K) [IsClosedImmersion u]
      (i : Fin m) (q : poly K i →ₐ[K] Γ(A.variety.left,u ⁻¹ᵁ U K i)),
      Q484.ChartFull.characterCutoff84 E u i q)
    (ball : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (plane : atgComplexFlat25)
    (mw : ∀ A : AbelianVariety ℚ, Module.Finite ℤ A.points)
    (A : AbelianVariety ℚ) (simple : d11ClosedSimple A)
    (powers : ∀ (P : AbelianVariety ℚ)
      (π : powerIndex A (AlgebraicClosure ℚ) → (P.variety ⟶ A.variety)),
      (∀ i, IsMonHom (π i)) →
      IsLimit (Fan.mk (f := fun _ : powerIndex A (AlgebraicClosure ℚ) => A.variety) P.variety π) →
      MilneDegreeSections25 P) :
    (∀ p : ℕ, ∀ [Fact p.Prime], waldschmidtAllSubgroups p A) ∧
    ∀ (P : AbelianVariety ℚ)
      (π : powerIndex A (AlgebraicClosure ℚ) → (P.variety ⟶ A.variety)),
      (∀ i, IsMonHom (π i)) →
      IsLimit (Fan.mk (f := fun _ : powerIndex A (AlgebraicClosure ℚ) => A.variety) P.variety π) →
      AddGroup.FG P.points ∧
      ∀ (B : AbelianVariety ℚ) (i : B.variety ⟶ P.variety) [IsMonHom i],
        IsClosedImmersion i.left →
    ∃ (C W : AbelianVariety ℚ) (k : C.variety ⟶ P.variety) (j : B.variety ⟶ W.variety)
      (l : C.variety ⟶ W.variety) (a : W.variety ⟶ P.variety)
      (u : P.variety ⟶ W.variety),
      j ≫ a = i ∧ l ≫ a = k ∧ IsFinite a.left ∧ Surjective a.left ∧
      Flat a.left ∧ IsMonHom u ∧ ∀ y : P.variety.left,
        i ≫ u = j ≫ W.multiplication (a.left.finrank y) ∧
        k ≫ u = l ≫ W.multiplication (a.left.finrank y) := by
  obtain ⟨_, _, _, hr⟩ :=
    characterRankAllPowerDegreeMW r distance cutoff ball extension comparison boundary plane
  refine ⟨hr A simple (Module.Finite.iff_addGroup_fg.mp (mw A)) powers, ?_⟩
  intro P π hom prod
  refine ⟨Module.Finite.iff_addGroup_fg.mp (mw P), ?_⟩
  intro B i hiMon hi
  exact milneBothInclusions25 P B (powers P π hom prod) i hi

end Q484.Main
