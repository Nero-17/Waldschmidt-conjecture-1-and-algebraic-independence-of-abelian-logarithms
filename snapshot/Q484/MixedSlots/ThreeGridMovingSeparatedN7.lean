import Q484.MixedSlots.ThreeGridMovingBetaN7
import Q484.MixedSlots.ThreeGridMovingNonTorsionN7

namespace Q484.ChartPhysical
open Q484.Crystal Q484.MixedSlots WeierstrassCurve.Affine
open scoped PeriodPair

variable [DecidableEq ℂ] (W : WeierstrassCurve.Affine ℂ) (L : PeriodPair)
    (π : ℂ →+ W.Point) (ker : ∀ u, π u = 0 ↔ u ∈ L.lattice)
    (coord : ∀ u ∉ L.lattice, ℘[L] u = affineCoords W (π u) false + W.b₂/12 ∧
      ℘'[L] u = 2*affineCoords W (π u) true + W.a₁*affineCoords W (π u) false + W.a₃)
    (N : ℕ) (η : L.lattice.toAddSubgroup →+ ℂ) (v : L.lattice.toAddSubgroup)
    (z b c : ℂ)

include ker coord in
theorem threeGridMovingSeparatedN7 (hz : z ∉ L.lattice) (hv : v.val = N • z)
    (hNb : N • π b ≠ 0) :
    b ∉ L.lattice ∧ z + b ∉ L.lattice ∧ ℘[L] z ≠ ℘[L] b ∧
    η v / (N : ℂ) + c - tracePeriodZeta L (z + b) =
      (η v / (N : ℂ) - tracePeriodZeta L z) + (c - tracePeriodZeta L b) -
        (℘'[L] z - ℘'[L] b) / (2 * (℘[L] z - ℘[L] b)) := by
  have hNz : N • π z = 0 := by
    rw [← map_nsmul, ← hv]
    exact (ker _).mpr v.property
  have hb : b ∉ L.lattice := by
    intro h
    exact hNb (by rw [(ker b).mpr h, nsmul_zero])
  have hs : z + b ∉ L.lattice := by
    intro h
    have ha := congrArg (fun P : W.Point => N • P) ((ker _).mpr h)
    simp only [map_add, nsmul_add, hNz, zero_add, nsmul_zero] at ha
    exact hNb ha
  have hm := threeGridMovingNonTorsionN7 W L π ker coord N z b hz hb hNz hNb
  exact ⟨hb, hs, hm, threeGridMovingBetaN7 W L π ker coord N η v z b c hz hb hm⟩

include ker coord in
theorem threeGridMovingOrderN7 (hz : z ∉ L.lattice) (hv : v.val = N • z)
    (hord : ¬ addOrderOf (π b) ∣ N) :
    b ∉ L.lattice ∧ z + b ∉ L.lattice ∧ ℘[L] z ≠ ℘[L] b ∧
    η v / (N : ℂ) + c - tracePeriodZeta L (z + b) =
      (η v / (N : ℂ) - tracePeriodZeta L z) + (c - tracePeriodZeta L b) -
        (℘'[L] z - ℘'[L] b) / (2 * (℘[L] z - ℘[L] b)) :=
  threeGridMovingSeparatedN7 W L π ker coord N η v z b c hz hv
    (fun h => hord (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h))

#print axioms threeGridMovingSeparatedN7
#print axioms threeGridMovingOrderN7
end Q484.ChartPhysical
