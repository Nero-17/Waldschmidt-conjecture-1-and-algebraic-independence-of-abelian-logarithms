import Q484.MixedSlots.ThreeGridBetaRead
import Q484.Crystal.TracePeriodSecant

namespace Q484.ChartPhysical
open Q484.Crystal Q484.CrystalFull
open scoped PeriodPair

theorem threeGridMovingBetaN7 [DecidableEq ℂ] (W : WeierstrassCurve.Affine ℂ) (L : PeriodPair)
    (π : ℂ →+ W.Point)
    (ker : ∀ u, π u = 0 ↔ u ∈ L.lattice)
    (coord : ∀ u ∉ L.lattice,
      ℘[L] u = affineCoords W (π u) false + W.b₂/12 ∧
      ℘'[L] u = 2*affineCoords W (π u) true +
        W.a₁*affineCoords W (π u) false + W.a₃)
    (N : ℕ) (η : L.lattice.toAddSubgroup →+ ℂ) (v : L.lattice.toAddSubgroup)
    (z b c : ℂ) (hz : z ∉ L.lattice) (hb : b ∉ L.lattice)
    (hm : ℘[L] z ≠ ℘[L] b) :
    η v / (N : ℂ) + c - tracePeriodZeta L (z + b) =
      (η v / (N : ℂ) - tracePeriodZeta L z) + (c - tracePeriodZeta L b) -
        (℘'[L] z - ℘'[L] b) / (2 * (℘[L] z - ℘[L] b)) := by
  have hs := jetModelSlope_zeta L (trace_period_secant W L π ker coord) z b hz hb hm
  rw [← hs]
  ring

#print axioms threeGridMovingBetaN7
end Q484.ChartPhysical
