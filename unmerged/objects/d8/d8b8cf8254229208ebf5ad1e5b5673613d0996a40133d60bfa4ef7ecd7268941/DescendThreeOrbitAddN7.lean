import Q484.CrystalFull.DescendThreeOrbitN7
import Q484.CrystalFull.DescendThreeAllN7
namespace Q484.ChartPhysical
open Q484.Crystal Q484.CrystalFull Q484.Height WeierstrassCurve.Affine
theorem descendThreeOrbitAddN7
{K L M : Type} [Field K] [Field M] [Field L]
    [Algebra K M] [Algebra K L] [Algebra M L] [IsScalarTower K M L]
    [DecidableEq L] [DecidableEq M] (E : WeierstrassCurve.Affine K)
    (Q : Point (E.baseChange M)) (T : Point (E.baseChange L))
    (lift : Point.map (W' := E) (IsScalarTower.toAlgHom K M L) Q = T)
    (g : L ≃ₐ[K] L) (γ : M ≃ₐ[K] M)
    (restrict : ∀ x, g (algebraMap M L x) = algebraMap M L (γ x))
    (fixed : Point.map (W' := E) g.toAlgHom T = T) :
    Point.map (W' := E) γ.toAlgHom Q = Q ∧
    ∀ b, γ (affineCoords (E.baseChange M) Q b) =
      affineCoords (E.baseChange M) Q b := by
  obtain ⟨orbit, coords⟩ := descendThreeOrbitN7 E Q T lift g γ restrict
  constructor
  · apply Point.map_injective (W' := E) (IsScalarTower.toAlgHom K M L)
    rw [orbit, fixed, lift]
  · intro b
    apply (algebraMap M L).injective
    rw [← coords b, fixed, ← lift]
    cases Q with
    | zero => change 0 = algebraMap M L 0; rw [map_zero]
    | some x y h => cases b <;> rfl
#print axioms descendThreeOrbitAddN7
end Q484.ChartPhysical
