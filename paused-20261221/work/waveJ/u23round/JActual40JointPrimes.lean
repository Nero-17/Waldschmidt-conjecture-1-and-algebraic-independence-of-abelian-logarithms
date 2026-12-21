import JActual40Tuple
import JPackSevenN40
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

theorem actual40_joint_primes (r : Q484.Refs25.Sources) (source : N7FiniteChartInput)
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
      ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime],
        ∃ (np : ℕ) (Dp : A.parameters (Fin np)), A.goodParameters Dp ∧
        ∃ logp : A.pointsOver ℚ_[p] →+ (Fin np → ℚ_[p]),
          A.normalizedLog p Dp (logp.comp (A.extend ℚ_[p])) ∧
        ∃ (nq : ℕ) (Dq : A.parameters (Fin nq)), A.goodParameters Dq ∧
        ∃ logq : A.pointsOver ℚ_[q] →+ (Fin nq → ℚ_[q]),
          A.normalizedLog q Dq (logq.comp (A.extend ℚ_[q])) ∧
          ∀ {m : ℕ} (x : Fin m → A.points) (U : Submodule ℚ (lieSpace A.variety A.origin)),
            let dp := finrank ℚ_[p] ((Submodule.span ℚ_[p] (Set.range (fun i : Fin m =>
              logp (A.extend ℚ_[p] (x i))))).map
                (rationalSubspace ℚ_[p] (U.map (parameterDifferential A Dp))).mkQ)
            let dq := finrank ℚ_[q] ((Submodule.span ℚ_[q] (Set.range (fun i : Fin m =>
              logq (A.extend ℚ_[q] (x i))))).map
                (rationalSubspace ℚ_[q] (U.map (parameterDifferential A Dq))).mkQ)
            let r := finrank ℤ (AddSubgroup.closure (Set.range x))
            let d := finrank ℚ (lieSpace A.variety A.origin) - finrank ℚ U
            dp = dq ∧ dp = min r d ∧ (r ≤ d → dq = r) ∧ (d ≤ r → dq = d) := by
  intro A hfinite hs hm p q hp hq
  have h := actual40_tuple_from_sources r (n7_model_for_n40 source) characterBound ball
    extension comparison boundary plane A hs hm
  obtain ⟨np,Dp,hDp,logp,hlp,hrp⟩ := h p
  obtain ⟨nq,Dq,hDq,logq,hlq,hrq⟩ := h q
  refine ⟨np,Dp,hDp,logp,hlp,nq,Dq,hDq,logq,hlq,?_⟩
  intro m x U
  exact ⟨(hrp x U).trans (hrq x U).symm,hrp x U,
    fun hle => (hrq x U).trans (min_eq_left hle),
    fun hle => (hrq x U).trans (min_eq_right hle)⟩
end Q484.Main
