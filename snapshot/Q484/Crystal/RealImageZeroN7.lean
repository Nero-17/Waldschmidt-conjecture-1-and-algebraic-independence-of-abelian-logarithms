import Q484.Crystal.ExceptionNeroRealizationSourceChart

namespace Q484.Crystal.NeroFirstCopy
open Q484.Curve WeierstrassCurve WeierstrassCurve.Projective

variable {F G : Type} [Field F] [DecidableEq F] [AddCommGroup G]
    (W : WeierstrassCurve.Projective F) [W.IsElliptic]

theorem firstDeuringRealImageZeroN7 (P : ellipticTriple W) :
    P.val 2 ≠ 0 ↔ tripleToAffine W P ≠ 0 := by
  change P.val 2 ≠ 0 ↔ Point.toAffine W P.val ≠ 0
  constructor
  · intro hz he
    have hp := (ellipticTriple_iff W P.val).mpr P.property
    rw [Point.toAffine_of_Z_ne_zero hp hz] at he
    cases he
  · intro h hz
    exact h (Point.toAffine_of_Z_eq_zero hz)

theorem firstDeuringRealImageGroupN7
    (rep : G → ellipticTriple W)
    (separate : ∀ x y, (rep x).val ≈ (rep y).val → x = y)
    (exhaust : ∀ P : ellipticTriple W, ∃ x, (rep x).val ≈ P.val)
    (plus : ∀ x y, (rep (x+y)).val ≈ W.add (rep x).val (rep y).val)
    (x : G) : (rep x).val 2 ≠ 0 ↔ x ≠ 0 := by
  rw [firstDeuringRealImageZeroN7 W (rep x)]
  let e := sourceChartCoord W rep separate exhaust plus
  change e x ≠ 0 ↔ x ≠ 0
  exact not_congr (map_eq_zero_iff e e.injective)

#print axioms firstDeuringRealImageZeroN7
#print axioms firstDeuringRealImageGroupN7
end Q484.Crystal.NeroFirstCopy
