import Q484.MixedFull.ZeroToric
import Q484.Mixed.LogRestrict

namespace Q484.Mixed
open Q484.Geometry

/-- LGK, Theorem 1.1, first sentence. The source is an algebraic closure
of ℚ. The target is a complete algebraically closed extension of ℚ_p with
dense algebraic part. Only the standard branch on algebraic units is used. -/
def LGKTheoremOne : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L],
    Dense {z : L | IsAlgebraic ℚ_[p] z} →
    ∃ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f ∧
      ∀ (T : Type) [Fintype T] (a : T → Kˣ),
      LinearIndependent ℚ (fun i => (f (a i)).toAdd) →
      AlgebraicIndependent K (fun i => (f (a i)).toAdd)

theorem LGKTheoremOne.restrict (lgk : LGKTheoremOne) : LGKLogarithms := by
  intro K _ _ _ p hp L _ _ _ _ _ _ dense T _ a f hf hi
  letI : IsUltrametricDist L := (local_norm p L).1
  let j : AlgebraicClosure K →ₐ[K] L := IsAlgClosed.lift
  letI : Algebra (AlgebraicClosure K) L := j.toRingHom.toAlgebra
  letI : IsScalarTower K (AlgebraicClosure K) L :=
    IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
  letI : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  obtain ⟨g,hg,hfree⟩ := lgk (AlgebraicClosure K) p L dense
  have hu := normalized_log_exists_unique (p := p) (local_norm p L).2.2.1 (algebraMap K L)
  have he := hu.unique hf (hg.restrict (F := K))
  rw [he] at hi ⊢
  let b := fun i => Units.map (algebraMap K (AlgebraicClosure K)).toMonoidHom (a i)
  exact (hfree T b hi).restrictScalars (algebraMap ℚ (AlgebraicClosure K)).injective

#print axioms LGKTheoremOne.restrict
end Q484.Mixed

