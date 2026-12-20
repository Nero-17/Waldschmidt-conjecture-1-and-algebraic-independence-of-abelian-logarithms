import GeometricArgs
import Q484.HeightSilvermanGeometric
import Q484.Refs25.GeometricAssembly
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

theorem geometricArgsFromSilverman
    (periods : ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
      (Ω : Type) [Field Ω] [CharZero Ω] [Algebra K Ω] [IsAlgClosure K Ω]
      [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
      (A : AbelianVariety K) (E : VectorExtension A),
      (baseChangeExtension Ω E).universal → bostPeriods E)
    (finiteFlat : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), A.MilneFiniteFlat)
    (dimension : ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic ℚ Ω]
    (A : AbelianVariety Ω), Q484.Rank.BostDimension A)
    (torsion : ∀ (K : Type) [Field K] [NumberField K] (L : Type) [Field L] [CharZero L]
    [IsAlgClosed L], ∀ (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (k : ℕ)
      (W : Set (fwBase A s k)) (a : ℕ), IsClosed W → IsIrreducible W →
      topologicalKrullDim W = a →
      ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ b : Over.mk s ⟶ incidencePower (Fin k) A.variety,
        let fiber := {x : Over.mk s ⟶ incidencePower (Fin k) A.variety |
          fwProductPow A s k N x = fwProductPow A s k N b ∧
          fwEval A s k (fwProductEquiv A s k x) ∈ W}
        fiber.Finite ∧ fiber.ncard ≤ C * N ^ (2*a))
    (symmetric : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), SilvermanGeometric (K := K) A)
    (division : ∀ {K : Type} [Field K] [NumberField K] (Ω : Type) [Field Ω] [CharZero Ω]
    [Algebra K Ω] [IsAlgClosure K Ω] (A : AbelianVariety K) (P : A.points),
    ActionCDLower A P Ω)
    (model : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), milneGoodModel A)
    (normalization : ∀ {K : Type} [Field K] [NumberField K] (Ω : Type) [Field Ω] [CharZero Ω]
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
          Algebra.IsEtaleAt (𝓞 K) w) : GeometricSources := by
  exact geometricArgs periods finiteFlat dimension torsion (fun A => (symmetric A).symmetric) division model normalization

#print axioms geometricArgsFromSilverman
end Q484.Refs25

