import DivActual
import CMTower

namespace Q484.JointCrystal
open Q484.Geometry Q484.Height WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj

theorem cm_division_tower_of_milne
    {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L] [Algebra K L]
    [IsAlgClosed L] [DecidableEq K] [DecidableEq L]
    (W : WeierstrassCurve.Affine K) (P : I → W.Point)
    {A : AbelianVariety K} (milne : A.MilneFiniteFlat)
    (b : A.pointsOver L ≃+ Point (W.baseChange L)) :
    ∃ tower : Nat.Primes → ℕ → I → Point (W.baseChange L),
      (∀ l j, l.val • tower l 0 j = weierstrassBasePoint W L (P j)) ∧
      (∀ m k i, m.val • tower m (k+1) i = tower m k i) := by
  exact cm_division_tower_of_divisible (L := L) W P
    (cm_div_actual (A := A) (L := L) milne b)

end Q484.JointCrystal
