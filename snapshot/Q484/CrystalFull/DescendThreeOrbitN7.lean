import Q484.CrystalFull.DescendThreeBettiN7

namespace Q484.ChartPhysical
open Q484.Height Q484.JointCrystal Q484.Crystal WeierstrassCurve.Affine

theorem descendThreeOrbitN7 {K L M : Type} [Field K] [Field M] [Field L]
    [Algebra K M] [Algebra K L] [Algebra M L] [IsScalarTower K M L]
    [DecidableEq L] [DecidableEq M] (E : WeierstrassCurve.Affine K)
    (Q : Point (E.baseChange M)) (T : Point (E.baseChange L))
    (lift : Point.map (W' := E) (IsScalarTower.toAlgHom K M L) Q = T)
    (g : L ≃ₐ[K] L) (γ : M ≃ₐ[K] M)
    (restrict : ∀ x, g (algebraMap M L x) = algebraMap M L (γ x)) :
    Point.map (W' := E) (IsScalarTower.toAlgHom K M L)
        (Point.map (W' := E) γ.toAlgHom Q) = Point.map (W' := E) g.toAlgHom T ∧
    ∀ b, affineCoords (E.baseChange L) (Point.map (W' := E) g.toAlgHom T) b =
      algebraMap M L (γ (affineCoords (E.baseChange M) Q b)) := by
  rw [← lift]
  cases Q with
  | zero =>
    refine ⟨rfl, fun b => ?_⟩
    change 0 = algebraMap M L (γ 0)
    rw [map_zero, map_zero]
  | some x y h =>
    constructor
    · change Point.some (algebraMap M L (γ x)) (algebraMap M L (γ y)) _ =
        Point.some (g (algebraMap M L x)) (g (algebraMap M L y)) _
      congr 1 <;> exact (restrict _).symm
    · intro b
      cases b
      · exact restrict x
      · exact restrict y

#print axioms descendThreeOrbitN7
end Q484.ChartPhysical
