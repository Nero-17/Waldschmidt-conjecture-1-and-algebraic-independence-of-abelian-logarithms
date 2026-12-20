import Q484.Boundary25.Flux
import Q484.MixedThresholdNew
open Module Q484.QuantTheta Q484.Mixed Q484.Main Q484.Geometry
open Q484.Spectral Q484.Perimeter Q484.OneEquation Q484.General
open Q484.Crystal.NeroFirstCopy Q484.Tensor
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

theorem allBasesFromPlane25 (refs : ClassicalReferences)
    (cd : productKummerLower) (lgk : LGKTheoremOne)
    (source : n7PositiveExtension) (ref : ATG58Boundary71Plane25)
    (plane : ∃ raw : ProbeGlobalCost, SJPlaneN7 raw)
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z}) (A : AbelianVariety K)
    (E : VectorExtension A) (hu : E.universal) :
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
  obtain ⟨flux, seed⟩ := firstSpectrumBoundary25 source ref plane
  exact all_places_measure_bases (arithmeticReferences refs.inputs) cd lgk flux seed
    refs.symmetric refs.dimension refs.torsion refs.distance refs.ball refs.characterBound
    K p L hd A E hu

#print axioms allBasesFromPlane25
end Q484.ReceivingFull
