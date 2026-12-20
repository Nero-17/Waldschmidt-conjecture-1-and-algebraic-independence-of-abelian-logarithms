import Q484.Unnumbered.ChordOpenN6
import Q484.Curve.ProjectiveCoordinates
namespace Q484.Unnumbered
open Q484.Curve Q484.Geometry WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1800000

theorem chord_plusN6 (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    {K : Type} [Field K] [CharZero K] [DecidableEq K] (x y : E.pointsOver K) :
    let P := (c.rep K x).val
    let Q := (c.rep K y).val
    let R := (c.rep K (x+y)).val
    P 2 ≠ 0 → Q 2 ≠ 0 → R 2 ≠ 0 →
    P 0 * Q 2 - Q 0 * P 2 ≠ 0 → chordCleared P Q R := by
  intro P Q R hp hq hr hd
  apply (chord_affine P Q R hp hq hr hd).mpr
  intro m
  have hn : P 0 / P 2 ≠ Q 0 / Q 2 := by
    intro e
    exact hd (sub_eq_zero.mpr ((div_eq_div_iff hp hq).mp e))
  have hm : (P 1 / P 2 - Q 1 / Q 2) / (P 0 / P 2 - Q 0 / Q 2) = m := by
    rw [div_sub_div _ _ _ _ hp hq, div_sub_div _ _ _ _ hp hq,
      div_div_div_cancel_right₀ (mul_ne_zero hp hq)]
    unfold m
    ring_nf
  have h := (c.affineEquiv K).map_add x y
  change WeierstrassCurve.Projective.Point.toAffine (descentProjective K) R =
    WeierstrassCurve.Projective.Point.toAffine (descentProjective K) P +
    WeierstrassCurve.Projective.Point.toAffine (descentProjective K) Q at h
  have hP : (descentProjective K).Nonsingular P :=
    (ellipticTriple_iff _ _).mpr (c.rep K x).property
  have hQ : (descentProjective K).Nonsingular Q :=
    (ellipticTriple_iff _ _).mpr (c.rep K y).property
  have hR : (descentProjective K).Nonsingular R :=
    (ellipticTriple_iff _ _).mpr (c.rep K (x+y)).property
  rw [WeierstrassCurve.Projective.Point.toAffine_of_Z_ne_zero hR hr,
      WeierstrassCurve.Projective.Point.toAffine_of_Z_ne_zero hP hp,
      WeierstrassCurve.Projective.Point.toAffine_of_Z_ne_zero hQ hq,
      Point.add_of_X_ne hn,Point.some.injEq] at h
  simp only [addY,negY,negAddY,addX,slope_of_X_ne hn,hm,descentProjective,
    WeierstrassCurve.toProjective,WeierstrassCurve.Projective.toAffine,descentCurve,
    zero_mul,add_zero,sub_zero] at h
  refine ⟨by linear_combination h.1,?_⟩
  linear_combination h.2 + m * h.1

#print axioms chord_plusN6
end Q484.Unnumbered

