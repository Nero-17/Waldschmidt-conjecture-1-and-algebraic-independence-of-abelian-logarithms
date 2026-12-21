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

open Module
theorem actualMilneAllLiftsAndRank (r : Q484.Refs25.Sources) (distance : corpetModel)
    (cutoff : ∀ {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
      {A : AbelianVariety K} (E : VectorExtension A) {m : ℕ}
      (u : A.variety.left ⟶ space (Fin m) K) [IsClosedImmersion u]
      (i : Fin m) (q : poly K i →ₐ[K] Γ(A.variety.left,u ⁻¹ᵁ U K i)),
      Q484.ChartFull.characterCutoff84 E u i q)
    (ball : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (plane : atgComplexFlat25)
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (B : AbelianVariety K) (E : VectorExtension B) (hu : E.universal)
    (y : B.points) (hy : B.cyclicDense y)
    (mw : ∀ A : AbelianVariety ℚ, Module.Finite ℤ A.points)
    (A : AbelianVariety ℚ) (simple : d11ClosedSimple A)
    (powers : ∀ (P : AbelianVariety ℚ)
      (π : powerIndex A (AlgebraicClosure ℚ) → (P.variety ⟶ A.variety)),
      (∀ i, IsMonHom (π i)) →
      IsLimit (Fan.mk (f := fun _ : powerIndex A (AlgebraicClosure ℚ) => A.variety) P.variety π) →
      MilneDegreeSections25 P) :
    (∀ q : ℕ, ∀ [Fact q.Prime], waldschmidtAllSubgroups q A) ∧
    let g := finrank K (lieSpace B.variety B.origin)
    finrank K (lieSpace E.total E.origin) = 2 * g ∧
    (∃ x : E.points, E.project (fieldSource K) x = y) ∧
    ∀ (b : Basis (Fin (2 * g)) K (lieSpace E.total E.origin))
      (c : Basis (Fin g) K (lieSpace B.variety B.origin)),
    ∃ (C : E.parameters (Fin (2 * g))) (D : B.parameters (Fin g))
      (log : E.points →+ (Fin (2 * g) → L)),
      E.goodParameters C ∧ B.goodParameters D ∧
      (∀ v i, Lie.eval E.total E.origin v (C.germ i) = b.repr v i) ∧
      (∀ v i, Lie.eval B.variety B.origin v (D.germ i) = c.repr v i) ∧
      E.normalizedLog p C log ∧ B.normalizedLog p D (B.basisLog c p L) ∧
      AlgebraicIndependent K (B.basisLog c p L y) ∧
      ∀ x : E.points, E.project (fieldSource K) x = y → AlgebraicIndependent K (log x) := by
  obtain ⟨_, _, hb, hr⟩ :=
    characterRankAllPowerDegreeMW r distance cutoff ball extension comparison boundary plane
  refine ⟨hr A simple (Module.Finite.iff_addGroup_fg.mp (mw A)) powers, ?_⟩
  obtain ⟨hdim, _, _, hsurj, hE, hB⟩ := hb K p L hd B E hu
  refine ⟨hdim, hsurj y, ?_⟩
  intro b c
  obtain ⟨⟨C,hC,hbC⟩,log,hnorm,hind⟩ := hE b
  obtain ⟨⟨D,hD,hcD⟩,hbase,hindBase⟩ := hB c
  refine ⟨C,D,log,hC,hD,hbC,hcD,hnorm C hC hbC,hbase D hD hcD,hindBase y hy,?_⟩
  intro x hx
  apply hind x
  rwa [hx]

end Q484.Main
