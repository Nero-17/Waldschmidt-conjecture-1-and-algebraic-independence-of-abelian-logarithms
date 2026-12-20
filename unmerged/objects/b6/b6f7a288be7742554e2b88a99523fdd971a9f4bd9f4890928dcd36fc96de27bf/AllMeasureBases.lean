import Q484.QuantFull.EveryMeasureBasis
import Q484.QuantFull.QuotientMeasureBasis
import Q484.QuantFull.PureMeasure
open CategoryTheory AlgebraicGeometry Module
open scoped CategoryTheory.MonObj
namespace Q484.QuantTheta
open Q484.Geometry Q484.Mixed Q484.Quant
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def measuredCoordinates {Idx K L : Type} [Field K] [NormedField L] [Algebra K L]
    (N : ℕ) (z : Idx → L) : Prop :=
  AlgebraicIndependent K z ∧ (Nonempty Idx →
    (∀ r : ℕ, 2 ≤ r → ∀ D : ℝ, criticalExponent N r < D → ExactHeightMeasure z r D) ∧
    (∀ d₀ : ℕ, 1 ≤ d₀ → ∀ r : ℕ, 2 ≤ r → ∀ D : ℝ,
      criticalExponent N (d₀*r) < D → UniformFieldMeasure z r d₀ D))

theorem allMeasureBases (main : boundedDegreeMixedLogarithm)
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z}) (A : AbelianVariety K)
    (E : VectorExtension A) (hu : E.universal) (dim : Q484.Rank.BostDimension A) :
    let g := finrank K (lieSpace A.variety A.origin)
    (∀ b : Basis (Fin (2*g)) K (lieSpace E.total E.origin),
      ∃ log : E.points →+ (Fin (2*g) → L),
        (∀ C : E.parameters (Fin (2*g)), E.goodParameters C →
          (∀ v i, Lie.eval E.total E.origin v (C.germ i) = b.repr v i) →
          E.normalizedLog p C log) ∧
        ∀ x : E.points, A.cyclicDense (E.project (fieldSource K) x) →
          measuredCoordinates (K:=K) (2*g) (log x) ∧
          ∀ (T : Type) [Fintype T] (u : Kˣ), (u : K) = p →
            ∀ a : T → Kˣ, independentModP u a →
            ∀ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f →
              measuredCoordinates (K:=K) (2*g + Fintype.card T)
                (Sum.elim (log x) (fun i => (f (a i)).toAdd))) ∧
    ∀ b : Basis (Fin g) K (lieSpace A.variety A.origin),
      ∀ x : A.points, A.cyclicDense x →
        measuredCoordinates (K:=K) (2*g) (A.basisLog b p L x) ∧
        ∀ (T : Type) [Fintype T] (u : Kˣ), (u : K) = p →
          ∀ a : T → Kˣ, independentModP u a →
          ∀ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f →
            measuredCoordinates (K:=K) (2*g + Fintype.card T)
              (Sum.elim (A.basisLog b p L x) (fun i => (f (a i)).toAdd)) := by
  intro g
  constructor
  · intro b
    obtain ⟨_,log,hn,h⟩ := everyMeasureBasis main K p L hd A E hu b
    refine ⟨log,hn,?_⟩
    intro x hx
    have hpure := pureMeasure K p (2*g) (log x) (h x hx)
    refine ⟨⟨hpure.1,fun hne => hpure.2 (by simpa using Fintype.card_pos_iff.mpr hne)⟩,?_⟩
    intro T _ u hu' a ha f hf
    have hm := h x hx T u hu' a ha f hf
    exact ⟨hm.1,fun hne => hm.2 (by simpa using Fintype.card_pos_iff.mpr hne)⟩
  · intro b x hx
    have h := quotientMeasureBasis main K p L hd A E hu dim b x hx
    have hpure := pureMeasure K p (2*g) (A.basisLog b p L x) h
    refine ⟨⟨hpure.1,fun hne => hpure.2 (by simpa using Fintype.card_pos_iff.mpr hne)⟩,?_⟩
    intro T _ u hu' a ha f hf
    have hm := h T u hu' a ha f hf
    exact ⟨hm.1,fun hne => hm.2 (by simpa using Fintype.card_pos_iff.mpr hne)⟩

#print axioms allMeasureBases
end Q484.QuantTheta
