import Q484.MixedSlots.ThreeGridMovingSeparatedN7

namespace Q484.ChartPhysical
open Q484.Crystal WeierstrassCurve.Affine
open scoped PeriodPair

theorem threeGridMarkedBetaReadN7 {F : Type*} [Field F] [DecidableEq ℂ]
    (φ : F →+* ℂ) (W : WeierstrassCurve.Affine ℂ) (L : PeriodPair)
    (π : ℂ →+ W.Point) (ker : ∀ u, π u = 0 ↔ u ∈ L.lattice)
    (coord : ∀ u ∉ L.lattice, ℘[L] u = affineCoords W (π u) false + W.b₂/12 ∧
      ℘'[L] u = 2*affineCoords W (π u) true + W.a₁*affineCoords W (π u) false + W.a₃)
    (N : ℕ) (η : L.lattice.toAddSubgroup →+ ℂ) (v : L.lattice.toAddSubgroup)
    (z b c : ℂ) (hz : z ∉ L.lattice) (hv : v.val = N • z) (hNb : N • π b ≠ 0)
    (T B : Fin 3 → F)
    (ht : ∀ j, φ (T j) = ![η v / (N : ℂ) - tracePeriodZeta L z, ℘[L] z, ℘'[L] z] j)
    (hb : ∀ j, φ (B j) = ![c - tracePeriodZeta L b, ℘[L] b, ℘'[L] b] j) :
    b ∉ L.lattice ∧ z + b ∉ L.lattice ∧ T 1 ≠ B 1 ∧
    φ (T 0 + B 0 - (T 2 - B 2) / (2 * (T 1 - B 1))) =
      η v / (N : ℂ) + c - tracePeriodZeta L (z + b) := by
  obtain ⟨nb, ns, hm, hβ⟩ :=
    threeGridMovingSeparatedN7 W L π ker coord N η v z b c hz hv hNb
  have tx : φ (T 1) = ℘[L] z := ht 1
  have bx : φ (B 1) = ℘[L] b := hb 1
  refine ⟨nb, ns, ?_, ?_⟩
  · intro e
    exact hm (tx.symm.trans ((congrArg φ e).trans bx))
  · have ty : φ (T 2) = ℘'[L] z := ht 2
    have by' : φ (B 2) = ℘'[L] b := hb 2
    have tt : φ (T 0) = η v / (N : ℂ) - tracePeriodZeta L z := ht 0
    have bb : φ (B 0) = c - tracePeriodZeta L b := hb 0
    rw [map_sub, map_add, map_div₀, map_sub, map_mul, map_ofNat, map_sub,
      tt, bb, ty, by', tx, bx, hβ]

#print axioms threeGridMarkedBetaReadN7
end Q484.ChartPhysical
