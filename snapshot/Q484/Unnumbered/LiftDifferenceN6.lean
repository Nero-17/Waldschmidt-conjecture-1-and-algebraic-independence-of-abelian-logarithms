import Q484.Rank.ExtensionAnyLift

namespace Q484.Rank
open Q484.Geometry
open scoped Classical CategoryTheory.MonObj

/-- Two algebraic lifts of one point have logarithms differing by a vector
defined over the base field, with the difference of lifts in the kernel. -/
theorem lift_log_difference {K L : Type} [Field K] [NontriviallyNormedField L]
    [CharZero L] [Algebra K L] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    {A : AbelianVariety K} (G : VectorExtension A)
    {ρ : Type} [Fintype ρ] (D : G.parameters ρ) (hg : G.goodParameters D)
    (log : G.points →+ (ρ → L)) (hl : G.normalizedLog p D log)
    (R R' : G.points)
    (hs : G.project (fieldSource K) R = G.project (fieldSource K) R') :
    G.project (fieldSource K) (R - R') = 0 ∧
      ∃ c : ρ → K, log R - log R' = algebraMap K L ∘ c := by
  have hz : G.project (fieldSource K) (R - R') = 0 := by
    rw [map_sub, hs, sub_self]
  refine ⟨hz, ?_⟩
  rw [← map_sub]
  exact kernel_log G D hg p (Fact.out : p.Prime).pos (local_norm p L).2.2.1 log hl _ hz

#print axioms lift_log_difference
end Q484.Rank
