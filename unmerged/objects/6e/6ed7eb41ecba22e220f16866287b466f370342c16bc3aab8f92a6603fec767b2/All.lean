import Q484.Mixed25.Bases
import Q484.Mixed25.Remond
open Module Q484.QuantTheta Q484.Mixed Q484.Main Q484.Geometry
open Q484.Spectral Q484.Perimeter Q484.OneEquation Q484.General
open Q484.Crystal.NeroFirstCopy Q484.Tensor
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

def affineCD17Input25 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (Ω : Type) [Field Ω]
    [Algebra K Ω] [IsAlgClosure K Ω] (A : AbelianVariety K) (E : VectorExtension A)
    (T : Type) [Fintype T] (M : E.points × Additive (T → Kˣ)),
    ∃ c : ℕ, 0 < c ∧ AffineRemond25 E T M c Ω

theorem productLowerFromAffine25 (cd : affineCD17Input25) : productKummerLower := by
  intro K _ _ Ω _ _ _ A E T _ M
  obtain ⟨c, hc, h⟩ := cd K Ω A E T M
  exact ⟨c, hc, scheme_of_affine25 E T h⟩

theorem allBasesFromAffine25 (refs : ClassicalReferences)
    (cd : affineCD17Input25) (lgk : LGKTheoremOne)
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
  exact allBasesFromPlane25 refs (productLowerFromAffine25 cd) lgk source ref plane K p L hd A E hu

#print axioms allBasesFromAffine25
end Q484.ReceivingFull
