import Q484.CrystalFull.DescendThreeBettiN7
namespace Q484.ChartPhysical
open Q484.Height Q484.JointCrystal Q484.Crystal WeierstrassCurve.Affine
theorem descendThreeLiftN7 {K L M : Type} [Field K] [Field M] [Field L]
    [Algebra K M] [Algebra K L] [Algebra M L] [IsScalarTower K M L]
    [DecidableEq L] [DecidableEq M] [Algebra L ℂ] {N : ℕ} [NeZero N]
    (E : WeierstrassCurve.Affine K) (betti : CurveBetti E L)
    (a : Point (E.baseChange L) → Bool → M)
    (ha : ∀ P, N • P = 0 → ∀ b, algebraMap M L (a P b) = affineCoords _ P b) :
    ∀ T : Point (E.baseChange L), N • T = 0 →
      ∃ Q : Point (E.baseChange M), N • Q = 0 ∧
        Point.map (W':=E) (IsScalarTower.toAlgHom K M L) Q = T := by
  obtain ⟨basis,compat⟩ := descendThreeBettiN7 E betti a ha
  intro T ht
  let b := betti.basis N (NeZero.ne N)
  let R : killedBy N (Point (E.baseChange L)) := ⟨T,ht⟩
  let Q := basis.symm (b R)
  refine ⟨Q.val,Q.property,?_⟩
  exact congrArg Subtype.val (b.injective ((compat Q).symm.trans (basis.apply_symm_apply (b R))))
#print axioms descendThreeLiftN7
end Q484.ChartPhysical
