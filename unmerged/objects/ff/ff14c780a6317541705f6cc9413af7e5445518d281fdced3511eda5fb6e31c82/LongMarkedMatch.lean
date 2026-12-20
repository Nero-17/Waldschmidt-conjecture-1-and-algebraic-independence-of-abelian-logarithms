import Q484.HeightFull.LongMarkedCurve
import Q484.HeightFull.GridModelEquiv
namespace Q484.HeightFull
open Q484.Height Q484.Height.MarkedProjection NumberField WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 3000000
theorem longMarkedMatch {F : Type} [Field F] [CharZero F] [DecidableEq F]
    (E D : WeierstrassCurve.Affine F) [E.IsElliptic] [D.IsElliptic]
    (h1 : D.a₁ = 0) (h2 : D.a₂ = 0) (h3 : D.a₃ = 0)
    (h4 : D.a₄ = -E.c₄/48) (h6 : D.a₆ = -E.c₆/864)
    {x y u v : F} (h : D.Nonsingular x y) (k : D.Nonsingular u v) (hne : x ≠ u) :
    let P := Point.some _ _ h
    let T := Point.some _ _ k
    let f := (gridModelEquiv E D h1 h2 h3 h4 h6).symm
    markedX (P+T) - E.b₂/12 = markedX (f P + f T) ∧
    markedX (P-T) - E.b₂/12 = markedX (f P - f T) := by
  intro P T f
  rw [← map_add,← map_sub]
  unfold P T
  rw [Point.add_of_X_ne hne,sub_eq_add_neg (Point.some _ _ h),Point.neg_some,Point.add_of_X_ne hne]
  exact ⟨rfl,rfl⟩
#print axioms longMarkedMatch
end Q484.HeightFull
