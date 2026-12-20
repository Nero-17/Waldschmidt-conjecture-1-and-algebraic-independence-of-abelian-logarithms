import Q484.CrystalFull.DescendThreeBettiN7

namespace Q484.ChartPhysical
open Q484.Height Q484.JointCrystal Q484.Crystal WeierstrassCurve.Affine

theorem descendThreeLabelsN7 {K L M : Type} [Field K] [Field M] [Field L]
    [Algebra K M] [Algebra K L] [Algebra M L] [IsScalarTower K M L]
    [DecidableEq L] [DecidableEq M] [Algebra L ℂ] {N : ℕ} [NeZero N]
    (E : WeierstrassCurve.Affine K) (betti : CurveBetti E L)
    (a : Point (E.baseChange L) → Bool → M)
    (ha : ∀ P, N • P = 0 → ∀ b, algebraMap M L (a P b) = affineCoords _ P b) :
    ∃ basis : killedBy N (Point (E.baseChange M)) ≃+ ZMod N × ZMod N,
    ∃ Q : ZMod N × ZMod N → Point (E.baseChange M),
      (∀ v, Q v = (basis.symm v).val) ∧
      (∀ v, N • Q v = 0) ∧
      (∀ v, Point.map (W' := E) (IsScalarTower.toAlgHom K M L) (Q v) =
        ((betti.basis N (NeZero.ne N)).symm v).val) ∧
      (∀ v, Q v ≠ 0 ↔ v ≠ 0) ∧
      (∀ v w, Q (v + w) = Q v + Q w) ∧
      (∀ (n : ℕ) v, Q (n • v) = n • Q v) := by
  obtain ⟨basis, hb⟩ := descendThreeBettiN7 E betti a ha
  refine ⟨basis, fun v => (basis.symm v).val, fun _ => rfl,
    fun v => (basis.symm v).property, ?_, ?_, ?_, ?_⟩
  · intro v
    have h := congrArg (betti.basis N (NeZero.ne N)).symm (hb (basis.symm v))
    rw [AddEquiv.symm_apply_apply, AddEquiv.apply_symm_apply] at h
    exact congrArg Subtype.val h.symm
  · intro v
    apply not_congr
    constructor
    · intro h
      have h' : basis.symm v = 0 := Subtype.ext h
      exact basis.symm.injective (h'.trans (map_zero basis.symm).symm)
    · rintro rfl
      exact congrArg Subtype.val (map_zero basis.symm)
  · intro v w
    exact congrArg Subtype.val (map_add basis.symm v w)
  · intro n v
    exact congrArg Subtype.val (map_nsmul basis.symm n v)

#print axioms descendThreeLabelsN7
end Q484.ChartPhysical

