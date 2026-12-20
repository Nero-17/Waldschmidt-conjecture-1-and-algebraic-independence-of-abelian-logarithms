import Q484.Geometry.AllBasis
import Q484.QuantFull.MeasureStatement

namespace Q484.QuantTheta
open Q484.Geometry Q484.Mixed Q484.Quant Module
open scoped CategoryTheory.MonObj

variable (main : boundedDegreeMixedLogarithm)
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (A : AbelianVariety K) (E : VectorExtension A) (hu : E.universal)

include main hd hu

theorem everyMeasureBasis {n : ℕ} (b : Basis (Fin n) K (lieSpace E.total E.origin)) :
    (∃ C : E.parameters (Fin n), E.goodParameters C ∧
      ∀ v i, Lie.eval E.total E.origin v (C.germ i) = b.repr v i) ∧
    ∃ log : E.points →+ (Fin n → L),
      (∀ C : E.parameters (Fin n), E.goodParameters C →
        (∀ v i, Lie.eval E.total E.origin v (C.germ i) = b.repr v i) →
        E.normalizedLog p C log) ∧
          ∀ x : E.points, A.cyclicDense (E.project (fieldSource K) x) →
            ∀ (T : Type) [Fintype T] (u : Kˣ), (u : K) = p →
            ∀ a : T → Kˣ, independentModP u a →
            ∀ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f →
              let z := Sum.elim (log x) (fun i => (f (a i)).toAdd)
              AlgebraicIndependent K z ∧ (0 < n + Fintype.card T →
                (∀ r : ℕ, 2 ≤ r → ∀ E : ℝ, criticalExponent (n + Fintype.card T) r < E →
                  ExactHeightMeasure z r E) ∧
                (∀ d₀ : ℕ, 1 ≤ d₀ → ∀ r : ℕ, 2 ≤ r → ∀ E : ℝ,
                  criticalExponent (n + Fintype.card T) (d₀*r) < E → UniformFieldMeasure z r d₀ E)) := by
  obtain ⟨_,charts⟩ := main K p L hd A E hu
  obtain ⟨C,hc,ec⟩ := E.basisChart b
  obtain ⟨f,hf,all⟩ := charts n C hc
  refine ⟨⟨C,hc,ec⟩,f,?_,all⟩
  intro D hD ed
  obtain ⟨g,hg,_⟩ := charts n D hD
  have eq := E.normalizedLog_same_differentials C D hc hD
    (fun v i => (ec v i).trans (ed v i).symm) p f g hf hg
  exact eq.symm ▸ hg

theorem everyMeasureBasisAt (dim : Q484.Rank.BostDimension A) :
  let g := finrank K (lieSpace A.variety A.origin)
  finrank K (lieSpace E.total E.origin) = 2 * g ∧
  Nonempty (Basis (Fin (2 * g)) K (lieSpace E.total E.origin)) ∧
  Nonempty (Basis (Fin g) K (lieSpace A.variety A.origin)) ∧
  Function.Surjective (E.project (fieldSource K)) ∧
  ∀ b : Basis (Fin (2 * g)) K (lieSpace E.total E.origin),
    (∃ C : E.parameters (Fin (2 * g)), E.goodParameters C ∧
      ∀ v i, Lie.eval E.total E.origin v (C.germ i) = b.repr v i) ∧
    ∃ log : E.points →+ (Fin (2 * g) → L),
      (∀ C : E.parameters (Fin (2 * g)), E.goodParameters C →
        (∀ v i, Lie.eval E.total E.origin v (C.germ i) = b.repr v i) →
        E.normalizedLog p C log) ∧
          ∀ x : E.points, A.cyclicDense (E.project (fieldSource K) x) →
            ∀ (T : Type) [Fintype T] (u : Kˣ), (u : K) = p →
            ∀ a : T → Kˣ, independentModP u a →
            ∀ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f →
              let z := Sum.elim (log x) (fun i => (f (a i)).toAdd)
              AlgebraicIndependent K z ∧ (0 < 2 * g + Fintype.card T →
                (∀ r : ℕ, 2 ≤ r → ∀ E : ℝ, criticalExponent (2 * g + Fintype.card T) r < E →
                  ExactHeightMeasure z r E) ∧
                (∀ d₀ : ℕ, 1 ≤ d₀ → ∀ r : ℕ, 2 ≤ r → ∀ E : ℝ,
                  criticalExponent (2 * g + Fintype.card T) (d₀*r) < E → UniformFieldMeasure z r d₀ E)) := by
  intro g
  have he : finrank K (lieSpace E.total E.origin) = 2 * g := by
    rw [Q484.Rank.extension_lie_dimension E, dim.degree E hu, two_mul]
  have := E.tangent_finite
  have hA := lieSpace_finite A.variety A.origin
  refine ⟨he, ?_, ⟨Module.finBasis K (lieSpace A.variety A.origin)⟩, (main K p L hd A E hu).1,
    everyMeasureBasis main K p L hd A E hu⟩
  rw [← he]
  exact ⟨Module.finBasis K (lieSpace E.total E.origin)⟩

#print axioms everyMeasureBasis
#print axioms everyMeasureBasisAt
end Q484.QuantTheta
