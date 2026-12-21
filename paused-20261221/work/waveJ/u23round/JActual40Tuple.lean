import JActual40Sources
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

theorem actual40_generator_span (K : Type) [Field K] {G V : Type}
    [AddCommGroup G] [AddCommGroup V] [Module K V] {m : ℕ}
    (x : Fin m → G) (f : G →+ V) :
    Submodule.span K (Set.range (fun g : AddSubgroup.closure (Set.range x) => f g.val)) =
      Submodule.span K (Set.range (fun i => f (x i))) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    have h : AddSubgroup.closure (Set.range x) ≤
        (Submodule.span K (Set.range (fun i => f (x i)))).toAddSubgroup.comap f := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨i,rfl⟩
      change f (x i) ∈ Submodule.span K (Set.range (fun j => f (x j)))
      exact Submodule.subset_span ⟨i,rfl⟩
    exact h g.property
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨⟨x i,AddSubgroup.subset_closure ⟨i,rfl⟩⟩,rfl⟩

theorem actual40_tuple_from_sources (r : Q484.Refs25.Sources) (distance : corpetModel)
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
            ∀ {m : ℕ} (x : Fin m → A.points) (U : Submodule ℚ (lieSpace A.variety A.origin)),
              finrank ℚ_[p] ((Submodule.span ℚ_[p] (Set.range (fun i : Fin m =>
                log (A.extend ℚ_[p] (x i))))).map
                  (rationalSubspace ℚ_[p] (U.map (parameterDifferential A D))).mkQ) =
                min (finrank ℤ (AddSubgroup.closure (Set.range x))) (finrank ℚ (lieSpace A.variety A.origin) - finrank ℚ U) := by
  intro A hfinite hs hm p hp
  obtain ⟨n,D,hD,log,hl,hproj⟩ := actual40_intrinsic_from_sources r distance characterBound
    ball extension comparison boundary plane A hs hm p
  refine ⟨n,D,hD,log,hl,?_⟩
  intro m x U
  have he := actual40_generator_span ℚ_[p] x (log.comp (A.extend ℚ_[p]))
  have ht := hproj (AddSubgroup.closure (Set.range x)) U
  simp only [AddMonoidHom.comp_apply] at he
  rw [he] at ht
  exact ht
end Q484.Main
