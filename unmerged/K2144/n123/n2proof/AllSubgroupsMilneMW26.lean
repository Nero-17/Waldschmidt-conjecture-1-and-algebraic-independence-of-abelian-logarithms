import Q484.Main.CharacterIntroduction25
import Q484.Refs25.IsogenyDegree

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

theorem allSubgroupsMilneMW26 (r : Q484.Refs25.Sources) (distance : corpetModel)
    (cutoff : ∀ {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
      {A : AbelianVariety K} (E : VectorExtension A) {m : ℕ}
      (u : A.variety.left ⟶ space (Fin m) K) [IsClosedImmersion u]
      (i : Fin m) (q : poly K i →ₐ[K] Γ(A.variety.left,u ⁻¹ᵁ U K i)),
      Q484.ChartFull.characterCutoff84 E u i q)
    (ball : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (plane : atgComplexFlat25)
    (mw : ∀ A : AbelianVariety ℚ, Module.Finite ℤ A.points) :
    ∀ (A : AbelianVariety ℚ), d11ClosedSimple A →
      (∀ (P : AbelianVariety ℚ)
        (π : powerIndex A (AlgebraicClosure ℚ) → (P.variety ⟶ A.variety)),
        (∀ i, IsMonHom (π i)) →
        IsLimit (Fan.mk (f := fun _ : powerIndex A (AlgebraicClosure ℚ) => A.variety) P.variety π) →
        MilneDegreeSections25 P) →
      ∀ p : ℕ, ∀ [Fact p.Prime],
        ∃ (n : ℕ) (D : A.parameters (Fin n)), A.goodParameters D ∧
          ∃ exp : (Fin n → ℚ_[p]) → A.pointsOver ℚ_[p],
            HasFDerivAt (padicValues A p D ∘ exp) (ContinuousLinearMap.id ℚ_[p] (Fin n → ℚ_[p])) 0 ∧
          ∃ (log : A.pointsOver ℚ_[p] →+ (Fin n → ℚ_[p])) (V : AddSubgroup (A.pointsOver ℚ_[p])),
            Continuous log ∧ IsOpen (V : Set (A.pointsOver ℚ_[p])) ∧
            (∀ y ∈ V, exp (log y) = y) ∧ IsOpen (log '' (V : Set (A.pointsOver ℚ_[p]))) ∧
            A.normalizedLog p D (log.comp (A.extend ℚ_[p])) ∧
            generalPosition p A log ∧
            (∀ (Γ : AddSubgroup A.points) (U : Submodule ℚ (Fin n → ℚ)),
              finrank ℚ_[p] ((Submodule.span ℚ_[p] (Set.range (fun x : Γ =>
                log (A.extend ℚ_[p] x.val)))).map (rationalSubspace ℚ_[p] U).mkQ) =
                min (finrank ℤ Γ) (n - finrank ℚ U)) ∧
            ∀ Γ : AddSubgroup A.points,
          let Z := closure (Γ.map (A.extend ℚ_[p]) : Set (A.pointsOver ℚ_[p])) ∩
            (V : Set (A.pointsOver ℚ_[p]))
          ∃ S : Submodule ℚ_[p] (Fin n → ℚ_[p]),
            S = Submodule.span ℚ_[p] (Set.range (fun x : Γ => log (A.extend ℚ_[p] x.val))) ∧
            finrank ℚ_[p] S = min (finrank ℚ (lieSpace A.variety A.origin)) (finrank ℤ Γ) ∧
            ∃ O : Set S, IsOpen O ∧ ∃ e : Z ≃ₜ O,
            (∀ x : Z, (e x).val.val = log x) ∧
            (∀ y : O, (e.symm y).val = exp y.val.val) ∧
            (∃ f : (Fin n → ℚ_[p]) → S, AnalyticOnNhd ℚ_[p] f (padicValues A p D '' (V : Set (A.pointsOver ℚ_[p]))) ∧
              ∀ x : Z, f (padicValues A p D x) = (e x).val) ∧
            (∃ g : S → (Fin n → ℚ_[p]), AnalyticOnNhd ℚ_[p] g O ∧ ∀ y : O, g y.val = padicValues A p D (e.symm y))
    := by
  intro A simple powers
  letI : Module.Finite ℤ A.points := mw A
  refine (characterIntroduction25 r distance cutoff ball extension comparison boundary plane).2.2.2 A simple ?_
  intro P π hom prod
  exact d11MilneSectionsOfDegree25 P (powers P π hom prod)

#print axioms allSubgroupsMilneMW26
end Q484.Main
