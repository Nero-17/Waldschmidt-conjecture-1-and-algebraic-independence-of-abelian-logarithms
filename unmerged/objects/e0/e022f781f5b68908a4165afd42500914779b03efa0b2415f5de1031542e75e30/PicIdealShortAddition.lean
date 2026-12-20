import Q484.HeightFull.RankStandardSource
import Q484.HeightFull.RankLocalLaw
import Q484.Height.BernardiChartQ

namespace Q484.Height
open Filter Topology Q484.Signed
open scoped Classical
local instance picShortPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

def rankShortAdditionSource : Prop :=
  ∀ (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes), W.Δ ≠ 0 →
    letI := rankProjectiveTopology W p
    ∀ {S : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) S),
      let D := bernardiChartMap (algebraMap ℚ ℚ_[p.val]) d
      let l := bernardiInverseT p.val D
      let T := fun A => bernardiProjectiveT W p.val (bernardiActualX W p.val A)
        (bernardiActualY W p.val A)
      ∀ᶠ z : bernardiFibre W p × bernardiFibre W p in 𝓝 0,
        l (T (z.1+z.2)) = l (T z.1) + l (T z.2)

#print axioms rankShortAdditionSource
end Q484.Height
