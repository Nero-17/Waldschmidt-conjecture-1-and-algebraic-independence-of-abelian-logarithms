import Q484.HeightFull.RankFineLimitModule
import Q484.HeightFull.RankFineBoundLinear
import Q484.HeightFull.RankFineLimitLog

namespace Q484.Height

variable (p : ℕ) [Fact p.Prime] (X : Type*) [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X]
    (f : X →+ ℚ_[p]) (hf : Continuous f)

/-- Continuous additive logarithms on compact groups descend linearly to the
actual p-adic completion, with scalars acting by their finite reductions. -/
noncomputable def rankFineLimitLinear : rankFineLimit p X →ₗ[ℤ_[p]] ℚ_[p] :=
  rankFineBoundLinear (rankFineLimitLog p X f hf) (rankFineLimitLogBound p X f hf)

theorem rankFineLimitLinear_apply (x : X) :
    rankFineLimitLinear p X f hf (rankFineLimitMap p X x) = f x :=
  rankFineLimitLogApply p X f hf x

#print axioms rankFineLimitLinear_apply
end Q484.Height
