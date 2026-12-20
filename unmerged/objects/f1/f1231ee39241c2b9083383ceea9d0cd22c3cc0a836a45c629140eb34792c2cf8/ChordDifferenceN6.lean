import Q484.Unnumbered.ChordConverseN6
import Q484.Unnumbered.OmegaPointValueN6
namespace Q484.Unnumbered
open Q484.Curve Q484.Geometry Q484.Rank WeierstrassCurve.Projective
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 2400000
private theorem difference_same_x {L : Type} [Field L] [CharZero L] [DecidableEq L]
    {a b d f : L} (h : (descentCurve L).Nonsingular a b)
    (k : (descentCurve L).Nonsingular d f) (e : a = d) :
    WeierstrassCurve.Affine.Point.some a b h = .some d f k ∨
    WeierstrassCurve.Affine.Point.some a b h = -WeierstrassCurve.Affine.Point.some d f k := by
  subst d
  have he := ((descentCurveEquation a b).mp h.1).trans ((descentCurveEquation a f).mp k.1).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
  · subst b
    exact Or.inl rfl
  · right
    rw [WeierstrassCurve.Affine.Point.neg_some,WeierstrassCurve.Affine.Point.some.injEq]
    simp [WeierstrassCurve.Affine.negY,descentCurve,he]

theorem chord_differenceN6 [DecidableEq Ω] (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    (x : (powerBaseObject E).points) (Q R : Fin 3 → Ω)
    (hQ : (descentProjective Ω).Nonsingular Q) (hR : (descentProjective Ω).Nonsingular R)
    (hq : Q 2 ≠ 0) (hr : R 2 ≠ 0)
    (hx : x ≠ 0)
    (hne : c.coordinates.t Ω ((extendedPoints E).symm x) ≠ Point.toAffine (descentProjective Ω) Q)
    (hneg : c.coordinates.t Ω ((extendedPoints E).symm x) ≠ -Point.toAffine (descentProjective Ω) Q)
    (eq : chordCleared (c.rep Ω ((extendedPoints E).symm x)).val Q R) :
    Point.toAffine (descentProjective Ω) R =
      c.coordinates.t Ω ((extendedPoints E).symm x) + Point.toAffine (descentProjective Ω) Q := by
  let P := (c.rep Ω ((extendedPoints E).symm x)).val
  have hp : P 2 ≠ 0 := (omega_point_z_ne_zero E c x).mpr hx
  have hP : (descentProjective Ω).Nonsingular P :=
    (ellipticTriple_iff _ _).mpr (c.rep Ω ((extendedPoints E).symm x)).property
  rw [← omega_point_value E c x] at hne hneg ⊢
  refine chord_converseN6 P Q R hP hQ hR hp hq hr ?_ eq
  intro hd
  have he := (div_eq_div_iff hp hq).mpr (sub_eq_zero.mp hd)
  have h : Point.toAffine (descentProjective Ω) P = Point.toAffine (descentProjective Ω) Q ∨
      Point.toAffine (descentProjective Ω) P = -Point.toAffine (descentProjective Ω) Q := by
    rw [Point.toAffine_of_Z_ne_zero hP hp, Point.toAffine_of_Z_ne_zero hQ hq]
    exact difference_same_x ((nonsingular_of_Z_ne_zero hp).mp hP)
      ((nonsingular_of_Z_ne_zero hq).mp hQ) he
  exact h.elim hne hneg

#print axioms chord_differenceN6
end Q484.Unnumbered
