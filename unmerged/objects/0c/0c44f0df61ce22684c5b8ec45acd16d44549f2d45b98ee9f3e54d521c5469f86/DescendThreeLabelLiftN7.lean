import Q484.CrystalFull.DescendThreeLabelsN7
namespace Q484.ChartPhysical
open Q484.Height Q484.JointCrystal Q484.Crystal WeierstrassCurve.Affine
theorem descendThreeLabelLiftN7 {K L M : Type} [Field K] [Field M] [Field L]
    [Algebra K M] [Algebra K L] [Algebra M L] [IsScalarTower K M L]
    [DecidableEq L] [DecidableEq M] [Algebra L ℂ] {N : ℕ} [NeZero N]
    (E : WeierstrassCurve.Affine K) (betti : CurveBetti E L)
    (a : Point (E.baseChange L) → Bool → M)
    (ha : ∀ P, N • P = 0 → ∀ b, algebraMap M L (a P b) = affineCoords _ P b) :
    ∃ basis : killedBy N (Point (E.baseChange M)) ≃+ ZMod N × ZMod N,
      ∀ (v : ZMod N × ZMod N) (Q : Point (E.baseChange M)),
        Point.map (W' := E) (IsScalarTower.toAlgHom K M L) Q =
          ((betti.basis N (NeZero.ne N)).symm v).val ↔ Q = (basis.symm v).val := by
  obtain ⟨basis,R,eq,_,lift,_⟩ := descendThreeLabelsN7 E betti a ha
  refine ⟨basis,?_⟩
  intro v Q
  rw [← eq v, ← lift v]
  exact (Point.map_injective (W':=E) (IsScalarTower.toAlgHom K M L)).eq_iff
#print axioms descendThreeLabelLiftN7
end Q484.ChartPhysical
