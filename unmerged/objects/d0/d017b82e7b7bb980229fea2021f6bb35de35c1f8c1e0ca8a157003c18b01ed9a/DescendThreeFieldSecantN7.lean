import Q484.CrystalFull.DescendThreeFieldN7
namespace Q484.ChartPhysical
open WeierstrassCurve.Affine
noncomputable def descendThreeSecantN7 {K : Type} [Field K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) (Q R : Point E) : K :=
  ((descendThreeXYN7 E R).2 - (descendThreeXYN7 E Q).2) /
    (2 * ((descendThreeXYN7 E R).1 - (descendThreeXYN7 E Q).1))
theorem descendThreeFieldSecantN7
    {K M M' L : Type} [Field K] [Field M] [Field M'] [Field L]
    [Algebra K M] [Algebra K M'] [Algebra K L] [Algebra M L] [Algebra M' L]
    [IsScalarTower K M L] [IsScalarTower K M' L]
    [DecidableEq M] [DecidableEq M'] [DecidableEq L]
    (E : WeierstrassCurve.Affine K)
    (Q R : Point (E.baseChange M)) (Q' R' : Point (E.baseChange M'))
    (P T : Point (E.baseChange L))
    (hQ : Point.map (W' := E) (IsScalarTower.toAlgHom K M L) Q = P)
    (hQ' : Point.map (W' := E) (IsScalarTower.toAlgHom K M' L) Q' = P)
    (hR : Point.map (W' := E) (IsScalarTower.toAlgHom K M L) R = T)
    (hR' : Point.map (W' := E) (IsScalarTower.toAlgHom K M' L) R' = T) :
    algebraMap M L (descendThreeSecantN7 (E.baseChange M) Q R) =
      algebraMap M' L (descendThreeSecantN7 (E.baseChange M') Q' R') := by
  have hP := descendThreeFieldN7 E Q Q' P hQ hQ'
  have hT := descendThreeFieldN7 E R R' T hR hR'
  simp only [descendThreeSecantN7, map_div₀, map_sub, map_mul, map_ofNat]
  exact congrArg₂ (fun u v : L × L => (v.2 - u.2) / (2 * (v.1 - u.1))) hP hT
#print axioms descendThreeFieldSecantN7
end Q484.ChartPhysical
