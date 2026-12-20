import Q484.Main.Introduction25
import Q484.Refs25.Assemble
import Q484.Refs25.Isogeny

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

/-- Separate the two classical inputs to the isogeny step. -/
structure MilneSections25 (P : AbelianVariety ℚ) : Prop where
  complement : ∀ (B : AbelianVariety ℚ) (i : B.variety ⟶ P.variety)
      [IsMonHom i], IsClosedImmersion i.left →
      ∃ (C W : AbelianVariety ℚ) (q : W.variety ⟶ B.variety)
        (t : W.variety ⟶ C.variety) (_hq : IsMonHom q) (_ht : IsMonHom t)
        (_h : IsLimit (BinaryFan.mk q t))
        (k : C.variety ⟶ P.variety) (_hk : IsMonHom k),
        let a := (q ≫ i) * (t ≫ k)
        IsMonHom a ∧ IsFinite a.left ∧ Surjective a.left
  inverse : ∀ (W : AbelianVariety ℚ) (a : W.variety ⟶ P.variety)
      [IsMonHom a], IsFinite a.left → Surjective a.left →
      Flat a.left ∧ ∃ (u : P.variety ⟶ W.variety) (_hu : IsMonHom u),
        ∀ y : P.variety.left, a ≫ u = W.multiplication (a.left.finrank y)

/-- The two introduction statements with the Section One data assembled
from their individual inputs. The section estimate is only used on characters. -/
theorem sourceIntroduction25 (r : Q484.Refs25.Sources) (distance : corpetModel)
    (characterBound : ∀ {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
      {A : AbelianVariety K} (E : VectorExtension A) {m : ℕ}
      (u : A.variety.left ⟶ space (Fin m) K) [IsClosedImmersion u]
      (i : Fin m) (q : poly K i →ₐ[K] Γ(A.variety.left,u ⁻¹ᵁ U K i)),
      Q484.ChartFull.characterSection84 E u i q)
    (ball : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (plane : atgComplexFlat25) :
    allPlacesUniversalLogarithm ∧ allPlacesAbelianLogarithm ∧
    (∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
      (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
      [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L],
      Dense {z : L | IsAlgebraic ℚ_[p] z} →
      ∀ (A : AbelianVariety K) (E : VectorExtension A), E.universal →
        basisLogarithmsAt K p L A E) ∧
    (∀ (A : AbelianVariety ℚ) [Module.Finite ℤ A.points], d11ClosedSimple A →
      (∀ (P : AbelianVariety ℚ)
        (π : powerIndex A (AlgebraicClosure ℚ) → (P.variety ⟶ A.variety)),
        (∀ i, IsMonHom (π i)) →
        IsLimit (Fan.mk (f := fun _ : powerIndex A (AlgebraicClosure ℚ) => A.variety) P.variety π) →
        MilneSections25 P) →
      ∀ p : ℕ, ∀ [Fact p.Prime], waldschmidtAllSubgroups p A) := by
  obtain ⟨hu,ha,hb,hr⟩ := introduction25
    (Q484.Refs25.classicalReferences r distance characterBound ball)
    extension comparison boundary plane
  refine ⟨hu,ha,hb,?_⟩
  intro A hA hsimple powers
  refine hr A hsimple ?_
  intro P π hom prod
  obtain ⟨comp,inv⟩ := powers P π hom prod
  exact d11MilneIsogenyFromSections25 P comp inv

#print axioms sourceIntroduction25
end Q484.Main

