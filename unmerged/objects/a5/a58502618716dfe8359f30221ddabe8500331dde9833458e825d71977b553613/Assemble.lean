import Q484.Main.SectionOne
import Q484.HeightFull.ActionCDDivision
import Q484.Refs25.Periods
import Q484.Refs25.Torsion
import Q484.Refs25.Normalization
open NumberField
open Q484.Projection Q484.Projection.ProjectiveChart Q484.Division Q484.Local
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Spread Filter Topology
open scoped CategoryTheory.MonObj TensorProduct Classical
open Q484.Readout Q484.TangentBase MvPolynomial
namespace Q484.Refs25
open Q484.Main Q484.HeightFull
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology


open Q484.AddChange Q484.PositiveSection Q484.Mixed Q484.Tensor Q484.Spectral Q484.Arch
open CategoryTheory.Limits Q484.Rank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

structure Sources : Prop where
  periods : ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
      (Ω : Type) [Field Ω] [CharZero Ω] [Algebra K Ω] [IsAlgClosure K Ω]
      [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
      (A : AbelianVariety K) (E : VectorExtension A),
      (baseChangeExtension Ω E).universal → bostPeriods E
  finiteFlat : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), A.MilneFiniteFlat
  dimension : ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic ℚ Ω]
    (A : AbelianVariety Ω), Q484.Rank.BostDimension A
  torsion : ∀ (K : Type) [Field K] [NumberField K] (L : Type) [Field L] [CharZero L]
    [IsAlgClosed L], ∀ (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (d k : ℕ),
      ∀ Z : Set (incidencePower (Fin k) A.variety).left,
        IsClosed Z → Z.Nonempty → topologicalKrullDim Z ≤ d →
        ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ b : Fin k → (Over.mk s ⟶ A.variety),
          ∃ T : Finset (Fin k → (Over.mk s ⟶ A.variety)),
            (∀ u : Fin k → (Over.mk s ⟶ A.variety), u ∈ T ↔ (∀ i, u i ^ N = b i ^ N) ∧
              (Pi.lift u).left (⊥ : PrimeSpectrum L) ∈ Z) ∧
            T.card ≤ C * N ^ (2*d)
  symmetric : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), SymmetricHeight (K := K) A
  division : ∀ {K : Type} [Field K] [NumberField K] (Ω : Type) [Field Ω] [CharZero Ω]
    [Algebra K Ω] [IsAlgClosure K Ω] (A : AbelianVariety K) (P : A.points),
    ActionCDLower A P Ω
  model : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), milneGoodModel A
  normalization : ∀ {K : Type} [Field K] [NumberField K] (Ω : Type) [Field Ω] [CharZero Ω]
    [Algebra K Ω] [IsAlgClosure K Ω] [IsAlgClosed Ω] [IsGalois K Ω]
    (A : AbelianVariety K),
    ∀ (U : (Spec (.of (𝓞 K))).Opens), GoodModel A U →
    ∀ P : A.points, ∀ n : ℕ, 0 < n →
    ∀ D : IntermediateField K Ω, ∀ [NumberField D],
      D = IntermediateField.adjoin K
        (fiberCoordinates A.variety n (A.extend Ω P)) →
      ∀ (v : Ideal (𝓞 K)) [hv : v.IsMaximal],
        (⟨v, inferInstance⟩ : PrimeSpectrum (𝓞 K)) ∈ basePrimes U → (n : 𝓞 K) ∉ v →
        ∀ (w : Ideal (𝓞 D)) [w.IsMaximal] [w.LiesOver v],
          Algebra.IsEtaleAt (𝓞 K) w

theorem classicalReferences (r : Sources) (distance : corpetModel)
    (characterBound : ∀ {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) {m : ℕ}
    (u : A.variety.left ⟶ space (Fin m) K) [IsClosedImmersion u]
    (i : Fin m) (q : poly K i →ₐ[K] Γ(A.variety.left,u ⁻¹ᵁ U K i)),
    Q484.ChartFull.characterSection84 E u i q)
    (ball : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F) :
    ClassicalReferences where
  periods := periods_of_compatible_embedding r.periods
  finiteFlat := r.finiteFlat
  dimension := r.dimension
  torsion := by
    intro K _ _ L _ _ _
    exact powerTorsionSource_of_FW_cosets (K := K) (L := L) (r.torsion K L)
  distance := distance
  symmetric := r.symmetric
  characterBound := characterBound
  division := by
    intro K _ _ Ω _ _ _ _ A P _
    exact actionCDDivision A P Ω (r.division Ω A P)
  model := r.model
  normalization := by
    intro K _ _ Ω _ _ _ _ _ _ A
    exact (normalization_iff_etaleAt Ω A).mpr (r.normalization Ω A)
  ball := ball

#print axioms classicalReferences
end Q484.Refs25
