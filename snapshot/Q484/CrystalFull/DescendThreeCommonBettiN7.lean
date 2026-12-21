import Q484.CrystalFull.DescendThreeCommonReadN7
import Q484.CrystalFull.DescendThreeLabelLiftN7
namespace Q484.ChartPhysical
open Q484.Height Q484.JointCrystal Q484.Crystal Q484.CrystalFull WeierstrassCurve.Affine
set_option maxHeartbeats 1800000
theorem descendThreeCommonBettiN7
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
      (AddEquiv.refl (killedBy N (Point (E.baseChange M')))) C) :
    ∃ (basis : killedBy N (Point (E.baseChange M)) ≃+ ZMod N × ZMod N)
      (basis' : killedBy N (Point (E.baseChange M')) ≃+ ZMod N × ZMod N),
      ∀ v : ZMod N × ZMod N, v ≠ 0 →
        algebraMap M L (B (basis.symm v).val) = algebraMap M' L (C (basis'.symm v).val) ∧
        Prod.map (algebraMap M L) (algebraMap M L)
          (descendThreeXYN7 (E.baseChange M) (basis.symm v).val) =
        Prod.map (algebraMap M' L) (algebraMap M' L)
          (descendThreeXYN7 (E.baseChange M') (basis'.symm v).val) := by
  obtain ⟨basis, lift⟩ := descendThreeLabelLiftN7 E betti a ha
  obtain ⟨basis', lift'⟩ := descendThreeLabelLiftN7 E betti a' ha'
  refine ⟨basis, basis', ?_⟩
  intro v hv
  have np : ((betti.basis N (NeZero.ne N)).symm v).val ≠ 0 := by
    intro e
    apply hv
    apply (betti.basis N (NeZero.ne N)).symm.injective
    rw [map_zero]
    exact Subtype.ext e
  obtain ⟨T,T',h,h',eq,xy⟩ := descendThreeCommonReadN7 E betti a ha a' ha' B C lawB lawC
    ((betti.basis N (NeZero.ne N)).symm v).val
    ((betti.basis N (NeZero.ne N)).symm v).property np
  rw [← (lift v T).mp h, ← (lift' v T').mp h']
  exact ⟨eq, xy⟩
#print axioms descendThreeCommonBettiN7
end Q484.ChartPhysical
