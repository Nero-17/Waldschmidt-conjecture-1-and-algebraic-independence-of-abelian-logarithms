import Q484.Refs25.Assemble
import Q484.Refs25.TorsionComponents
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

structure GeometricSources : Prop where
  periods : ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
      (Ω : Type) [Field Ω] [CharZero Ω] [Algebra K Ω] [IsAlgClosure K Ω]
      [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
      (A : AbelianVariety K) (E : VectorExtension A),
      (baseChangeExtension Ω E).universal → bostPeriods E
  finiteFlat : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), A.MilneFiniteFlat
  dimension : ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic ℚ Ω]
    (A : AbelianVariety Ω), Q484.Rank.BostDimension A
  torsion : ∀ (K : Type) [Field K] [NumberField K] (L : Type) [Field L] [CharZero L]
    [IsAlgClosed L], ∀ (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ)
      (W : Set (fwBase A s k)) (a : ℕ), IsClosed W → IsIrreducible W →
      topologicalKrullDim W = a →
      ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ b : Over.mk s ⟶ incidencePower (Fin k) A.variety,
        ∃ T : Finset (Over.mk s ⟶ incidencePower (Fin k) A.variety),
          (∀ x : Over.mk s ⟶ incidencePower (Fin k) A.variety, x ∈ T ↔
            fwProductPow A s k N x = fwProductPow A s k N b ∧
            fwEval A s k (fwProductEquiv A s k x) ∈ W) ∧
          T.card ≤ C * N ^ (2*a)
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

theorem GeometricSources.assemble (r : GeometricSources)
    (baseDim : ∀ (K : Type) [Field K] [NumberField K] (L : Type) [Field L]
      [CharZero L] [IsAlgClosed L] (A : AbelianVariety K)
      (s : Spec (.of L) ⟶ Spec (.of K)) (d k : ℕ)
      (Z : Set (incidencePower (Fin k) A.variety).left), IsClosed Z →
      topologicalKrullDim Z ≤ d → topologicalKrullDim (fwClosed A s k Z) ≤ d)
    (components : ∀ (K : Type) [Field K] [NumberField K] (L : Type) [Field L]
      [CharZero L] [IsAlgClosed L] (A : AbelianVariety K)
      (s : Spec (.of L) ⟶ Spec (.of K)) (k d : ℕ)
      (Y : Set (fwBase A s k)), IsClosed Y → topologicalKrullDim Y ≤ d →
      ∃ (n : ℕ) (W : Fin n → Set (fwBase A s k)) (a : Fin n → ℕ),
        (∀ x, x ∈ Y ↔ ∃ i, x ∈ W i) ∧
        (∀ i, IsClosed (W i) ∧ IsIrreducible (W i) ∧ topologicalKrullDim (W i) = a i) ∧
        (∀ i, a i ≤ d)) : Sources where
  periods := r.periods
  finiteFlat := r.finiteFlat
  dimension := r.dimension
  torsion := by
    intro K _ _ L _ _ _
    exact fw_cosets_of_components (baseDim K L) (components K L) (r.torsion K L)
  symmetric := r.symmetric
  division := r.division
  model := r.model
  normalization := r.normalization

#print axioms GeometricSources.assemble
end Q484.Refs25


