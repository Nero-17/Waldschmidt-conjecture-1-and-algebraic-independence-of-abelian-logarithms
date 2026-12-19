import Q484.Crystal.TracePeriodSecant

namespace Q484.MixedSlots
open Q484.Crystal WeierstrassCurve.Affine
open scoped PeriodPair

private theorem movingSameXN7 [DecidableEq ℂ] (W : WeierstrassCurve.Affine ℂ)
    (P Q : W.Point) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hx : affineCoords W P false = affineCoords W Q false) : P = Q ∨ P = -Q := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some u v g =>
      change x = u at hx
      subst u
      have hy := h.1
      have hv := g.1
      rw [equation_iff] at hy hv
      have e : (y - v) * (y - W.negY x v) = 0 := by
        unfold WeierstrassCurve.Affine.negY
        linear_combination hy - hv
      rcases mul_eq_zero.mp e with a | a
      · left
        rw [Point.some.injEq]
        exact ⟨rfl, sub_eq_zero.mp a⟩
      · right
        rw [Point.neg_some, Point.some.injEq]
        exact ⟨rfl, sub_eq_zero.mp a⟩

theorem threeGridMovingNonTorsionN7 [DecidableEq ℂ] (W : WeierstrassCurve.Affine ℂ)
    (L : PeriodPair) (π : ℂ →+ W.Point) (ker : ∀ u, π u = 0 ↔ u ∈ L.lattice)
    (coord : ∀ u ∉ L.lattice, ℘[L] u = affineCoords W (π u) false + W.b₂/12 ∧
      ℘'[L] u = 2*affineCoords W (π u) true + W.a₁*affineCoords W (π u) false + W.a₃)
    (N : ℕ) (z b : ℂ) (hz : z ∉ L.lattice) (hb : b ∉ L.lattice)
    (hNz : N • π z = 0) (hNb : N • π b ≠ 0) : ℘[L] z ≠ ℘[L] b := by
  intro he
  rw [(coord z hz).1, (coord b hb).1] at he
  apply hNb
  rcases movingSameXN7 W (π z) (π b) ((ker z).not.mpr hz) ((ker b).not.mpr hb)
      (add_right_cancel he) with h | h
  · rwa [← h]
  · have hs : π z + π b = 0 := by rw [h, neg_add_cancel]
    have ha := congrArg (fun P : W.Point => N • P) hs
    simpa only [nsmul_add, hNz, zero_add, nsmul_zero] using ha

#print axioms threeGridMovingNonTorsionN7
end Q484.MixedSlots
