import Q484.Curve.EllipticParameter
namespace Q484.Unnumbered
open Q484.Curve WeierstrassCurve.Affine
set_option maxHeartbeats 1500000

def chordB {K : Type*} [CommRing K] (a b x y : K) :=
  (y+b)^2 - (x+a)*(x-a)^2

def chordC {K : Type*} [CommRing K] (a b x y : K) :=
  (y+b)*(x*(x-a)^2 - chordB a b x y) - y*(x-a)^3

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem chordC_at (a b : K) (hb : b ≠ 0) :
    chordC a b a b = -(2*b)^3 ∧ chordC a b a b ≠ 0 := by
  have h : chordC a b a b = -(2*b)^3 := by unfold chordC chordB; ring
  exact ⟨h,h.symm ▸ neg_ne_zero.mpr (pow_ne_zero _ (mul_ne_zero (by norm_num) hb))⟩

theorem chord_parameterN6 {a b x y : K} (ha : (descentCurve K).Nonsingular a b)
    (hq : (descentCurve K).Nonsingular x y) (hx : x ≠ a) :
    ellipticParameter (Point.some x y hq - Point.some a b ha) =
      (-(x-a)*chordB a b x y) / chordC a b x y := by
  rw [sub_eq_add_neg,Point.neg_some,Point.add_of_X_ne hx]
  simp only [ellipticParameter,addY,negY,negAddY,addX,slope_of_X_ne hx,descentCurve,
    zero_mul,add_zero,sub_zero,sub_neg_eq_add]
  have hd := sub_ne_zero.mpr hx
  rw [← mul_div_mul_left _ _ (pow_ne_zero 3 hd)]
  congr 1 <;> simp only [chordC,chordB] <;> field_simp <;> ring

theorem chord_parameter_regularN6 {a b x y : K} (ha : (descentCurve K).Nonsingular a b)
    (hq : (descentCurve K).Nonsingular x y) (hc : chordC a b x y ≠ 0) :
    ellipticParameter (Point.some x y hq - Point.some a b ha) =
      (-(x-a)*chordB a b x y) / chordC a b x y := by
  by_cases hx : x = a
  · subst x
    have h := ((descentCurveEquation a y).mp hq.1).trans ((descentCurveEquation a b).mp ha.1).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
    · subst y
      rw [sub_self,sub_self,neg_zero,zero_mul,zero_div]
      rfl
    · exact False.elim (hc (by simp [chordC,h]))
  exact chord_parameterN6 ha hq hx

#print axioms chord_parameter_regularN6
end Q484.Unnumbered

