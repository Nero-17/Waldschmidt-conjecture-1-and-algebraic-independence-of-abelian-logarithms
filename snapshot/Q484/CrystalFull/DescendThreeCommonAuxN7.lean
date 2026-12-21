import Q484.CrystalFull.DescendThreeLiftN7
import Q484.CrystalFull.DescendThreeUniqueN7
import Q484.CrystalFull.DescendThreeFieldN7

namespace Q484.ChartPhysical
open Q484.Height Q484.JointCrystal Q484.Crystal Q484.CrystalFull WeierstrassCurve.Affine

theorem descendThreeCommonAuxN7 {K M M' L : Type}
    [Field K] [Field M] [Field M'] [Field L]
    [Algebra K M] [Algebra K M'] [Algebra K L] [Algebra M L] [Algebra M' L]
    [IsScalarTower K M L] [IsScalarTower K M' L]
    [DecidableEq M] [DecidableEq M'] [DecidableEq L] [Algebra L ℂ]
    {N : ℕ} [NeZero N]
    (E : WeierstrassCurve.Affine K) (betti : CurveBetti E L)
    (a : Point (E.baseChange L) → Bool → M)
    (ha : ∀ P, N • P = 0 → ∀ b, algebraMap M L (a P b) = affineCoords _ P b)
    (a' : Point (E.baseChange L) → Bool → M')
    (ha' : ∀ P, N • P = 0 → ∀ b, algebraMap M' L (a' P b) = affineCoords _ P b)
    (T : Point (E.baseChange M)) (hTN : N • T = 0) (hT : T ≠ 0) :
    ∃ R : Point (E.baseChange M), ∃ R' : Point (E.baseChange M'),
      Point.map (W' := E) (IsScalarTower.toAlgHom K M L) R =
        Point.map (W' := E) (IsScalarTower.toAlgHom K M' L) R' ∧
      N • R = 0 ∧ N • R' = 0 ∧
      ∀ j : ℕ, R + j • T ≠ 0 ∧ R + j • T ≠ T ∧ R + j • T ≠ -T := by
  obtain ⟨basis, _⟩ := descendThreeBettiN7 E betti a ha
  have card : Nat.card {P : Point (E.baseChange M) // N • P = 0} = N^2 := by
    change Nat.card (killedBy N (Point (E.baseChange M))) = N^2
    rw [Nat.card_congr basis.toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_prod, ZMod.card, pow_two]
  obtain ⟨R, hr, ho, _⟩ := threeGridBeta card (NeZero.pos N)
    (fun P => affineCoords (E.baseChange M) P false)
    (fun P => affineCoords (E.baseChange M) P true) T hTN hT
  obtain ⟨R', hr', heq⟩ := descendThreeLiftN7 E betti a' ha'
    (Point.map (W' := E) (IsScalarTower.toAlgHom K M L) R)
    (by rw [← map_nsmul, hr, map_zero])
  refine ⟨R, R', heq.symm, hr, hr', ?_⟩
  intro j
  obtain ⟨np, ne, nn, _⟩ := trace_slope_orbit_outside hTN ho j
  exact ⟨np, ne, nn⟩

#print axioms descendThreeCommonAuxN7
end Q484.ChartPhysical
