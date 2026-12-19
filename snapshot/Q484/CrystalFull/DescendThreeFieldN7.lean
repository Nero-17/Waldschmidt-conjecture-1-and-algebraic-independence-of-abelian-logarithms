import Q484.CrystalFull.DescendThreeBettiN7

namespace Q484.ChartPhysical
open Q484.Height Q484.JointCrystal Q484.Crystal WeierstrassCurve.Affine

noncomputable def descendThreeXYN7 {K : Type} [Field K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) (Q : Point E) : K × K :=
  if Q = 0 then (0,0) else
    (affineCoords E Q false + E.b₂ / 12,
     2 * affineCoords E Q true + E.a₁ * affineCoords E Q false + E.a₃)

variable {K M M' L : Type} [Field K] [Field M] [Field M'] [Field L]
  [Algebra K M] [Algebra K M'] [Algebra K L] [Algebra M L] [Algebra M' L]
  [IsScalarTower K M L] [IsScalarTower K M' L]
  [DecidableEq M] [DecidableEq M'] [DecidableEq L]

theorem descendThreeXYMapN7 (E : WeierstrassCurve.Affine K)
    (Q : Point (E.baseChange M)) (P : Point (E.baseChange L))
    (lift : Point.map (W' := E) (IsScalarTower.toAlgHom K M L) Q = P) :
    Prod.map (algebraMap M L) (algebraMap M L) (descendThreeXYN7 (E.baseChange M) Q) =
      descendThreeXYN7 (E.baseChange L) P := by
  rw [← lift]
  cases Q with
  | zero =>
    change (algebraMap M L 0, algebraMap M L 0) = ((0:L),0)
    rw [map_zero]
  | some x y h =>
    change (algebraMap M L (x + (E.baseChange M).b₂ / 12),
      algebraMap M L (2*y + algebraMap K M E.a₁*x + algebraMap K M E.a₃)) =
      (algebraMap M L x + (E.baseChange L).b₂ / 12,
       2*algebraMap M L y + algebraMap K L E.a₁*algebraMap M L x + algebraMap K L E.a₃)
    have hb (F : Type) [Field F] [Algebra K F] :
        (E.baseChange F).b₂ = algebraMap K F E.b₂ := by
      change (algebraMap K F E.a₁)^2 + 4 * algebraMap K F E.a₂ =
        algebraMap K F (E.a₁^2 + 4 * E.a₂)
      simp only [map_add, map_mul, map_pow, map_ofNat]
    rw [hb M, hb L]
    simp only [map_add, map_mul, map_div₀, map_ofNat, ← IsScalarTower.algebraMap_apply K M L]

theorem descendThreeFieldN7 (E : WeierstrassCurve.Affine K)
    (Q : Point (E.baseChange M)) (Q' : Point (E.baseChange M'))
    (P : Point (E.baseChange L))
    (lift : Point.map (W' := E) (IsScalarTower.toAlgHom K M L) Q = P)
    (lift' : Point.map (W' := E) (IsScalarTower.toAlgHom K M' L) Q' = P) :
    Prod.map (algebraMap M L) (algebraMap M L) (descendThreeXYN7 (E.baseChange M) Q) =
    Prod.map (algebraMap M' L) (algebraMap M' L) (descendThreeXYN7 (E.baseChange M') Q') :=
  (descendThreeXYMapN7 E Q P lift).trans (descendThreeXYMapN7 E Q' P lift').symm

#print axioms descendThreeFieldN7
end Q484.ChartPhysical
