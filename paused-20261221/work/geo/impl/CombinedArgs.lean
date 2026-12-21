import Q484.Charts25.Character
import Q484.Corpet25.Model
import Q484.Refs25.GeometricAssembly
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

open IsDedekindDomain Module
theorem classicalReferencesFromGeometricArgs (periods : ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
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
    (symmetric : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), SymmetricHeight (K := K) A)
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
          Algebra.IsEtaleAt (𝓞 K) w)
    (reduction : corpetReduction)
    (cutoff : ∀ {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) {m : ℕ}
    (u : A.variety.left ⟶ space (Fin m) K) [IsClosedImmersion u]
    (i : Fin m) (q : poly K i →ₐ[K] Γ(A.variety.left,u ⁻¹ᵁ U K i)),
    Q484.ChartFull.characterCutoff84 E u i q)
    (ball : ∀ (K : Type) [Field K] [NumberField K],
  ∀ (s : Finset (FinitePlace K)) (center : FinitePlace K → K)
    (radius : FinitePlace K → ℝ) (c : InfinitePlace K → ℂ) (r : InfinitePlace K → ℝ),
    (∀ v ∈ s, ∃ b : K, b ≠ 0 ∧ v b = radius v) →
    (∀ w, w.IsReal → (c w).im = 0) → (∀ w, 0 < r w) →
    ballThreshold K ≤ (∑ w : InfinitePlace K, (w.mult : ℝ) / finrank ℚ K * Real.log (r w)) +
      ∑ v ∈ s, Real.log (radius v) / finrank ℚ K →
    ∃ x : K, (∀ v ∉ s, v x ≤ 1) ∧ (∀ v ∈ s, v (x - center v) ≤ radius v) ∧
      ∀ w : InfinitePlace K, ‖w.embedding x - c w‖ ≤ r w) :
    ClassicalReferences := by
  have r : GeometricSources := {
    periods := periods
    finiteFlat := finiteFlat
    dimension := dimension
    symmetric := symmetric
    division := division
    model := model
    normalization := normalization
    torsion := by
      classical
      intro K _ _ L _ _ _ A s k W a hc hi hd
      obtain ⟨C, hC⟩ := torsion K L A s k W a hc hi hd
      refine ⟨C, fun N hN b => ?_⟩
      obtain ⟨hf, hb⟩ := hC N hN b
      refine ⟨hf.toFinset, fun x => hf.mem_toFinset, ?_⟩
      rw [← Set.ncard_coe_finset, hf.coe_toFinset]
      exact hb
  }
  refine classicalReferences r.toSources (corpetModel_of_reduction reduction) ?_ ?_
  · intro K _ _ _ A E m u _ i q
    exact Q484.ChartFull.characterSection84_of_cutoff E u i q (cutoff E u i q)
  · intro K _ _
    exact ball K

#print axioms classicalReferencesFromGeometricArgs
end Q484.Refs25





