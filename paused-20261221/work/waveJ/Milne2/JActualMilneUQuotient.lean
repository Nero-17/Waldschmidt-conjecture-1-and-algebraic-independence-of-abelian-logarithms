import JActualMilneU1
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

open Matrix
attribute [local instance] schemePointZariski
theorem actualMilneTupleQuotient (r : Q484.Refs25.Sources) (distance : corpetModel)
    (cutoff : ∀ {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
      {A : AbelianVariety K} (E : VectorExtension A) {m : ℕ}
      (u : A.variety.left ⟶ space (Fin m) K) [IsClosedImmersion u]
      (i : Fin m) (q : poly K i →ₐ[K] Γ(A.variety.left,u ⁻¹ᵁ U K i)),
      Q484.ChartFull.characterCutoff84 E u i q)
    (ball : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (plane : atgComplexFlat25)
    {K J : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [Fintype J] (A : AbelianVariety K) (x : J → A.points) {n : ℕ}
    (D : A.parameters (Fin n)) (hg : A.goodParameters D) :
    ∃ (F : FamilyGeometry A x) (a : ℕ) (z : F.B.points), 0 < a ∧
      F.B.trivialExtension.pointMap F.P.trivialExtension F.f z = a • F.point ∧
      F.B.cyclicDense z ∧
      (∀ (H : AddSubgroup F.P.points), IsClosed (H : Set F.P.points) →
        ∀ m : ℕ, 0 < m → m • F.point ∈ H →
          (F.B.trivialExtension.pointMap F.P.trivialExtension F.f).range ≤ H) ∧
      (∀ {G : Type} [AddGroup G] (q : F.P.points →+ G), IsClosed (q.ker : Set F.P.points) →
        ∀ m : ℕ, 0 < m → q (m • F.point) = 0 →
          q.comp (F.B.trivialExtension.pointMap F.P.trivialExtension F.f) = 0) ∧ ∀ (p : ℕ) [Fact p.Prime]
      (L : Type) [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L]
      [Algebra K L] [NormedAlgebra ℚ_[p] L], Dense {z : L | IsAlgebraic ℚ_[p] z} →
    ∃ log : A.points →+ (Fin n → L), A.normalizedLog p D log ∧
      let Y := Matrix.of (fun i j => log (x j) i)
      let T := F.columns D
      let M := Matrix.of (fun ij s => T s ij)
      let y := fun ij : Fin n × J => Y ij.1 ij.2
      RingHom.ker (aeval y : MvPolynomial (Fin n × J) K →ₐ[K] L) =
        Ideal.span (affineEquation (0 : Fin n × J → K) '' {v | v ᵥ* M = 0}) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = F.d ∧
      structuralRank K Y = Y.rank ∧ Y.rank = matrixSpaceRank K (Submodule.span K (Set.range T)) ∧
      structuralRank ℚ Y = matrixSpaceRank K (conjugateSpan (Submodule.span K (Set.range T))) := by
  obtain ⟨F,a,z,ha,hz,hd,hmin,hall⟩ := actualMilneTuple r distance cutoff ball
    extension comparison boundary plane A x D hg
  refine ⟨F,a,z,ha,hz,hd,hmin,?_,hall⟩
  intro G _ q hclosed m hm hkill
  have hrange := hmin q.ker hclosed m hm (AddMonoidHom.mem_ker.mpr hkill)
  apply AddMonoidHom.ext
  intro b
  exact AddMonoidHom.mem_ker.mp (hrange ⟨b,rfl⟩)

end Q484.Main
