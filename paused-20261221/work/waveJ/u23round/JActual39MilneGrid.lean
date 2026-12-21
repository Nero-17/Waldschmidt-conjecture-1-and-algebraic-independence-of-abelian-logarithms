import JActual39RationalGrid
import JActualMilneU1
import JPackSevenFiniteSource
import Q484.Refs25.Torsion
namespace Q484.Main
open Q484.Rank Q484.Geometry Q484.Spectral Q484.Tensor Q484.OneEquation
open Q484.Projection Q484.Projection.ProjectiveChart Q484.Division Q484.Local
open CategoryTheory AlgebraicGeometry Q484.Spread Filter Topology
open scoped CategoryTheory.MonObj CategoryTheory.Obj TensorProduct Classical
open Q484.Readout Q484.TangentBase MvPolynomial Q484.Refs25 CategoryTheory.Limits
open Q484.AddChange Q484.PositiveSection Q484.Mixed Q484.Arch
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

open Matrix
attribute [local instance] schemePointZariski
open Module
theorem actual39_milne_grid (r : Q484.Refs25.Sources) (source : N7BaseChartInput)
    (cutoff : ∀ {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
      {A : AbelianVariety K} (E : VectorExtension A) {m : ℕ}
      (u : A.variety.left ⟶ space (Fin m) K) [IsClosedImmersion u]
      (i : Fin m) (q : poly K i →ₐ[K] Γ(A.variety.left,u ⁻¹ᵁ U K i)),
      Q484.ChartFull.characterCutoff84 E u i q)
    (ball : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (plane : atgComplexFlat25)
    {n m : ℕ} (A : AbelianVariety ℚ) (b : Basis (Fin n) ℚ (lieSpace A.variety A.origin))
    (x : Fin m → A.points) :
    let B := baseChangeAbelian (AlgebraicClosure ℚ) A
    ∃ (F : FamilyGeometry B (geometricTuple A x)) (D : B.parameters (Fin n)),
      B.goodParameters D ∧ rationalBasisChart (AlgebraicClosure ℚ) A b D ∧
      (∃ (a : ℕ) (z : F.B.points), 0 < a ∧
        F.B.trivialExtension.pointMap F.P.trivialExtension F.f z = a • F.point ∧
        F.B.cyclicDense z ∧
        ∀ (H : AddSubgroup F.P.points), IsClosed (H : Set F.P.points) →
          ∀ m : ℕ, 0 < m → m • F.point ∈ H →
            (F.B.trivialExtension.pointMap F.P.trivialExtension F.f).range ≤ H) ∧
      (∀ (p : ℕ) [Fact p.Prime]
          (L : Type) [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L]
          [Algebra (AlgebraicClosure ℚ) L] [NormedAlgebra ℚ_[p] L], Dense {z : L | IsAlgebraic ℚ_[p] z} →
        letI : AddCommGroup B.points := schemePointsGroup B.variety (fieldSource (AlgebraicClosure ℚ))
        ∃ log : B.points →+ (Fin n → L), B.normalizedLog p D log ∧
          let Y := Matrix.of (fun i j => log (geometricTuple A x j) i)
          let T := F.columns D
          let M := Matrix.of (fun ij s => T s ij)
          let y := fun ij : Fin n × (Fin m) => Y ij.1 ij.2
          RingHom.ker (aeval y : MvPolynomial (Fin n × (Fin m)) (AlgebraicClosure ℚ) →ₐ[(AlgebraicClosure ℚ)] L) =
            Ideal.span (affineEquation (0 : Fin n × (Fin m) → (AlgebraicClosure ℚ)) '' {v | v ᵥ* M = 0}) ∧
          Algebra.trdeg (AlgebraicClosure ℚ) (IntermediateField.adjoin (AlgebraicClosure ℚ) (Set.range y)) = F.d ∧
          structuralRank (AlgebraicClosure ℚ) Y = Y.rank ∧ Y.rank = matrixSpaceRank (AlgebraicClosure ℚ) (Submodule.span (AlgebraicClosure ℚ) (Set.range T)) ∧
          structuralRank ℚ Y = matrixSpaceRank (AlgebraicClosure ℚ) (conjugateSpan (Submodule.span (AlgebraicClosure ℚ) (Set.range T)))) ∧
      let V := rationalPart (Submodule.span (AlgebraicClosure ℚ) (Set.range (F.columns D)))
      ∃ (s : ℕ) (e : Fin s → Fin n → Fin m → ℤ × ℕ)
        (c : Fin s → Fin (min n m + 1)),
        let M := actual39_decode_matrix e
        let Y := ∑ i, ((c i).val : ℚ) • M i
        (∀ i u v, 0 < (e i u v).2) ∧
        Submodule.span ℚ (Set.range fun i (z : Fin n × Fin m) => M i z.1 z.2) = V ∧
        (fun z : Fin n × Fin m => Y z.1 z.2) ∈ V ∧
        Y.rank = actual39_generic_rank M ∧ Y.rank = matrixSpaceRank ℚ V ∧
        ∀ (p : ℕ) [Fact p.Prime], basisDimension A b p ∧
          structuralRank ℚ (basisLogMatrix A b p x) = Y.rank ∧
          (basisLogMatrix A b p x).rank = Y.rank := by
  intro B
  obtain ⟨D,hD,hb,_⟩ := geometric_chart_entry (AlgebraicClosure ℚ) A b
  have distance := n7_base_for_n40 source
  obtain ⟨F,a,z,ha,hz,hd,hmin,htuple⟩ := actualMilneTuple r distance cutoff ball
    extension comparison boundary plane B (geometricTuple A x) D hD
  refine ⟨F,D,hD,hb,⟨a,z,ha,hz,hd,hmin⟩,htuple,?_⟩
  intro V
  let q := Module.finBasis ℚ V
  obtain ⟨e,hpos,heq,heff⟩ := actual39_decode (ganzFamily q)
  have hdec : actual39_decode_matrix e = ganzFamily q := heq
  have hr := actual39_ganz_basis q
  have hp := ganz_basis_all_places
    (characterRankAllPowerDegreeMW r distance cutoff ball extension comparison boundary plane).2.1
    A b x F D hD hb q
  simp only [actual39_generic_grid] at hp
  obtain ⟨c,hc,_,_⟩ := actual39_grid_witness (actual39_decode_matrix e)
  refine ⟨_,e,c,?_⟩
  intro M Y
  have hs : Submodule.span ℚ (Set.range fun i (z : Fin n × Fin m) => M i z.1 z.2) = V := by
    unfold M
    rw [hdec]
    exact ganzFamily_span q
  have hy : Y.rank = actual39_generic_rank (ganzFamily q) := hc.trans (heff.trans (actual39_generic_grid _))
  refine ⟨hpos,hs,?_,hc.trans (actual39_generic_grid M),hy.trans hr,?_⟩
  · have he : (fun z : Fin n × Fin m => Y z.1 z.2) =
        ∑ i, ((c i).val : ℚ) • (fun z : Fin n × Fin m => M i z.1 z.2) := by
      funext z
      simp only [Y, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply]
    rw [he]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    exact (Submodule.span_le.mp hs.le) ⟨i,rfl⟩
  · rw [hy]
    exact hp
end Q484.Main
