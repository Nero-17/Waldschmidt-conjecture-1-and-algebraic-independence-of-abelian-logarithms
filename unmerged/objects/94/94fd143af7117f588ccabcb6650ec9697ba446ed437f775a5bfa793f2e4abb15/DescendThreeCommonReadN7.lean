import Q484.CrystalFull.DescendThreeCommonSlopeN7
import Q484.CrystalFull.DescendThreeCommonAuxN7
namespace Q484.ChartPhysical
open Q484.Height Q484.JointCrystal Q484.Crystal Q484.CrystalFull WeierstrassCurve.Affine
set_option maxHeartbeats 1800000
theorem descendThreeCommonReadN7
    {K M M' L : Type} [Field K] [Field M] [Field M'] [Field L]
    [Algebra K M] [Algebra K M'] [Algebra K L] [Algebra M L] [Algebra M' L]
    [IsScalarTower K M L] [IsScalarTower K M' L]
    [DecidableEq M] [DecidableEq M'] [DecidableEq L]
    [Algebra L ℂ] [CharZero M] [CharZero M'] [CharZero L]
    {N : ℕ} [NeZero N] (E : WeierstrassCurve.Affine K) (betti : CurveBetti E L)
    (a : Point (E.baseChange L) → Bool → M)
    (ha : ∀ P, N • P = 0 → ∀ b, algebraMap M L (a P b) = affineCoords _ P b)
    (a' : Point (E.baseChange L) → Bool → M')
    (ha' : ∀ P, N • P = 0 → ∀ b, algebraMap M' L (a' P b) = affineCoords _ P b)
    (B : Point (E.baseChange M) → M) (C : Point (E.baseChange M') → M')
    (lawB : JetModelSlopeLaw (E.baseChange M) (E.baseChange M)
      (AddEquiv.refl (killedBy N (Point (E.baseChange M)))) B)
    (lawC : JetModelSlopeLaw (E.baseChange M') (E.baseChange M')
      (AddEquiv.refl (killedBy N (Point (E.baseChange M')))) C)
    (P : Point (E.baseChange L)) (hp : N • P = 0) (np : P ≠ 0) :
    ∃ (T : Point (E.baseChange M)) (T' : Point (E.baseChange M')),
      Point.map (W':=E) (IsScalarTower.toAlgHom K M L) T = P ∧
      Point.map (W':=E) (IsScalarTower.toAlgHom K M' L) T' = P ∧
      algebraMap M L (B T) = algebraMap M' L (C T') ∧
      Prod.map (algebraMap M L) (algebraMap M L) (descendThreeXYN7 (E.baseChange M) T) =
      Prod.map (algebraMap M' L) (algebraMap M' L) (descendThreeXYN7 (E.baseChange M') T') := by
  obtain ⟨T,ht,h⟩ := descendThreeLiftN7 E betti a ha P hp
  obtain ⟨T',ht',h'⟩ := descendThreeLiftN7 E betti a' ha' P hp
  have nt : T ≠ 0 := by
    intro e
    apply np
    rw [← h,e,map_zero]
  have nt' : T' ≠ 0 := by
    intro e
    apply np
    rw [← h',e,map_zero]
  refine ⟨T,T',h,h',?_,descendThreeFieldN7 E T T' P h h'⟩
  obtain ⟨R,R',hR,hr,hr',out⟩ := descendThreeCommonAuxN7 E betti a ha a' ha' T ht nt
  exact descendThreeCommonSlopeN7 E B C R T R' T' N hr ht hr' ht' nt nt' hR (h.trans h'.symm) out lawB lawC
#print axioms descendThreeCommonReadN7
end Q484.ChartPhysical
