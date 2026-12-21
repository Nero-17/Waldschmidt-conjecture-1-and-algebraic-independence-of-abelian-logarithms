import Q484.MixedFull.ZeroToric
import Q484.Rank.BostDimension
import Q484.Geometry.GlobalCover
import Q484.Geometry.Lift

namespace Q484.Mixed
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1400000

variable {K L : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {p : ℕ} [Fact p.Prime] [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]

theorem zero_universal_readout (lgk : LGKLogarithms)
    (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    {A : AbelianVariety K} (dim : Q484.Rank.BostDimension A)
    (hzero : Module.finrank K (lieSpace A.variety A.origin) = 0)
    {E : VectorExtension A} (hu : E.universal)
    {n : ℕ} (C : E.parameters (Fin n)) (hc : E.goodParameters C)
    (log : E.points →+ (Fin n → L)) (x : E.points)
    {T : Type} [Fintype T] {u : Kˣ} (hp : (u : K) = p)
    {a : T → Kˣ} (ha : independentModP u a)
    {f : Kˣ →* Multiplicative L} (hf : NormalizedLog p (algebraMap K L) f) :
    AlgebraicIndependent K (Sum.elim (log x) (fun i => (f (a i)).toAdd)) := by
  have hn := dim.parameter_dimension E hu C hc
  rw [hzero, mul_zero] at hn
  subst n
  have hi := lgk K p L dense T a f hf (ha.linear_logs hp hf)
  exact (empty_abelian_readout_iff _ _).mpr (hi.extendScalars K)

theorem zero_universal_mixed [IsAlgClosed K] (lgk : LGKLogarithms)
    (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    {A : AbelianVariety K} (dim : Q484.Rank.BostDimension A)
    (hzero : Module.finrank K (lieSpace A.variety A.origin) = 0)
    (E : VectorExtension A) (hu : E.universal) :
    Function.Surjective (E.project (fieldSource K)) ∧
    ∀ (n : ℕ) (C : E.parameters (Fin n)), E.goodParameters C →
      ∃ log : E.points →+ (Fin n → L), E.normalizedLog p C log ∧
        ∀ x : E.points, A.cyclicDense (E.project (fieldSource K) x) →
          ∀ (T : Type) [Fintype T] (u : Kˣ), (u : K) = p →
          ∀ a : T → Kˣ, independentModP u a →
          ∀ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f →
            AlgebraicIndependent K (Sum.elim (log x) (fun i => (f (a i)).toAdd)) := by
  refine ⟨E.project_surjective (L := K) (𝟙 (Spec (.of K))), ?_⟩
  intro n C hc
  obtain ⟨log,hl,_⟩ := E.exists_unique_normalizedLog (L := L) p C hc
  refine ⟨log,hl,?_⟩
  intro x _ T _ u hp a ha f hf
  exact zero_universal_readout lgk dense dim hzero hu C hc log x hp ha hf

#print axioms zero_universal_mixed
end Q484.Mixed
