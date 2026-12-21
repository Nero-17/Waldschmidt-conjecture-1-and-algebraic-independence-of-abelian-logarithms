import Q484.CrystalFull.DescendThreeCommonN7
import Q484.CrystalFull.DescendThreeOrbitLiftN7
import Q484.CrystalFull.DescendThreeOrbitAvoidN7
import Q484.CrystalFull.DescendThreeFieldSecantN7
import Q484.CrystalFull.DescendThreeDifferenceN7

namespace Q484.ChartPhysical
open Q484.Crystal Q484.CrystalFull Q484.Height WeierstrassCurve.Affine

theorem descendThreeCommonStepN7
    {M : Type} [Field M] [DecidableEq M] [CharZero M]
    (D : WeierstrassCurve M) {N : ℕ} [NeZero N] (B : Point D.toAffine → M)
    (law : JetModelSlopeLaw D D (AddEquiv.refl (killedBy N (Point D.toAffine))) B)
    (P T : Point D.toAffine) (hp : N • P = 0) (ht : N • T = 0)
    (np : P ≠ 0) (nt : T ≠ 0) (ne : P ≠ T) (nn : P ≠ -T) :
    B (P + T) = B P + B T - descendThreeSecantN7 D.toAffine T P := by
  have se := (trace_slope_coordinate D.toAffine T P nt np ne nn).symm
  simpa only [descendThreeSecantN7, descendThreeXYN7, if_neg np, if_neg nt] using
    descendThreeDifferenceN7 D B law P T hp ht np nt se

theorem descendThreeCommonSlopeN7
    {K M M' L : Type} [Field K] [Field M] [Field M'] [Field L]
    [CharZero M] [CharZero M'] [CharZero L]
    [Algebra K M] [Algebra K M'] [Algebra K L] [Algebra M L] [Algebra M' L]
    [IsScalarTower K M L] [IsScalarTower K M' L]
    [DecidableEq M] [DecidableEq M'] [DecidableEq L]
    (E : WeierstrassCurve.Affine K)
    (B : Point (E.baseChange M) → M) (C : Point (E.baseChange M') → M')
    (R T : Point (E.baseChange M)) (R' T' : Point (E.baseChange M'))
    (N : ℕ) [NeZero N]
    (hr : N • R = 0) (ht : N • T = 0) (hr' : N • R' = 0) (ht' : N • T' = 0)
    (nt : T ≠ 0) (nt' : T' ≠ 0)
    (hRmap : Point.map (W' := E) (IsScalarTower.toAlgHom K M L) R =
      Point.map (W' := E) (IsScalarTower.toAlgHom K M' L) R')
    (hTmap : Point.map (W' := E) (IsScalarTower.toAlgHom K M L) T =
      Point.map (W' := E) (IsScalarTower.toAlgHom K M' L) T')
    (out : ∀ j : ℕ, R + j • T ≠ 0 ∧ R + j • T ≠ T ∧ R + j • T ≠ -T)
    (lawB : JetModelSlopeLaw (E.baseChange M) (E.baseChange M)
      (AddEquiv.refl (killedBy N (Point (E.baseChange M)))) B)
    (lawC : JetModelSlopeLaw (E.baseChange M') (E.baseChange M')
      (AddEquiv.refl (killedBy N (Point (E.baseChange M')))) C) :
    algebraMap M L (B T) = algebraMap M' L (C T') := by
  have lift := descendThreeOrbitLiftN7
    (Point.map (W' := E) (IsScalarTower.toAlgHom K M L))
    (Point.map (W' := E) (IsScalarTower.toAlgHom K M' L))
    R T R' T' hRmap hTmap N hr ht hr' ht'
  have avoid := descendThreeOrbitAvoidN7
    (Point.map (W' := E) (IsScalarTower.toAlgHom K M L))
    (Point.map (W' := E) (IsScalarTower.toAlgHom K M' L))
    R T R' T' hRmap hTmap
    (Point.map_injective (W' := E) (IsScalarTower.toAlgHom K M L)) out
  refine descendThreeCommonN7 (algebraMap M L) (algebraMap M' L) B C R T R' T' N ht ht'
    (fun i => algebraMap M L (descendThreeSecantN7 (E.baseChange M) T (R + i • T))) ?_ ?_
  · intro i _
    obtain ⟨np, ne, nn⟩ := out i
    rw [succ_nsmul, ← add_assoc, descendThreeCommonStepN7 (E.baseChange M) B lawB
      (R + i • T) T (lift i).2.1 ht np nt ne nn, map_sub, map_add]
  · intro i _
    obtain ⟨np, ne, nn⟩ := avoid i
    have eq := descendThreeFieldSecantN7 E T (R + i • T) T' (R' + i • T')
      _ _ hTmap rfl (lift i).1 rfl
    rw [succ_nsmul, ← add_assoc, descendThreeCommonStepN7 (E.baseChange M') C lawC
      (R' + i • T') T' (lift i).2.2 ht' np nt' ne nn, map_sub, map_add, eq]

#print axioms descendThreeCommonStepN7
#print axioms descendThreeCommonSlopeN7
end Q484.ChartPhysical
