import Q484.CrystalFull.DescendThreeAllN7
namespace Q484.ChartPhysical
open Q484.Crystal Q484.CrystalFull Q484.Height WeierstrassCurve.Affine
theorem descendThreeRowsUniqueN7 {K L M : Type} [Field K] [Field M] [Field L]
    [Algebra K M] [Algebra K L] [Algebra M L] [IsScalarTower K M L]
    [DecidableEq L] [DecidableEq M] {A ι : Type}
    (E : ι → WeierstrassCurve.Affine K) (good : A → Prop)
    (T : A → ∀ i, Point ((E i).baseChange L))
    (S R : A → ∀ i, Point ((E i).baseChange M))
    (hs : ∀ y, good y → ∀ i, Point.map (W':=E i) (IsScalarTower.toAlgHom K M L) (S y i) = T y i)
    (hr : ∀ y, good y → ∀ i, Point.map (W':=E i) (IsScalarTower.toAlgHom K M L) (R y i) = T y i)
    (bs : ∀ y, ¬ good y → ∀ i, S y i = 0)
    (br : ∀ y, ¬ good y → ∀ i, R y i = 0) : S = R := by
  funext y i
  by_cases hy : good y
  · exact Point.map_injective (W':=E i) (IsScalarTower.toAlgHom K M L) ((hs y hy i).trans (hr y hy i).symm)
  · exact (bs y hy i).trans (br y hy i).symm
#print axioms descendThreeRowsUniqueN7
end Q484.ChartPhysical
