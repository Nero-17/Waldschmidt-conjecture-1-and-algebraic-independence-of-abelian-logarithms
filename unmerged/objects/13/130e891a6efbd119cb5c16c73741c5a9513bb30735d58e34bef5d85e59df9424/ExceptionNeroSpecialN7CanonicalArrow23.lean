import Q484.Crystal.ExceptionNeroSpecialN7LiftRead23
import Q484.Crystal.ExceptionNeroFirstVeluCanonical

namespace Q484.Crystal.NeroFirstCopy
open Q484.MixedSlots

theorem specialN7CanonicalArrow23 {L : Type} [Field L] [DecidableEq L]
    [IsAlgClosed L] [Infinite L] (W : WeierstrassCurve.Affine L) [W.IsElliptic]
    (ζ j : traceEndRing W) (l : Fin 4) :
    firstPeriodPointMaps j.val (firstPeriodPointW ζ.val) l =
      (firstQuotientArrow (2*ζ+1) j l).val := by
  let incl := (traceEndRing W).subtype
  change firstPeriodPointMaps (incl j) (firstPeriodPointW (incl ζ)) l =
    incl (firstQuotientArrow (2*ζ+1) j l)
  have scale (a : ℤ) (f : AddMonoid.End W.Point) : a • f = (a : AddMonoid.End W.Point) * f := by
    rw [← Int.cast_smul_eq_zsmul (AddMonoid.End W.Point), smul_eq_mul]
  have w : firstPeriodPointW (incl ζ) = incl (2*ζ+1) := by
    change (2 : ℤ) • incl ζ + (1 : AddMonoid.End W.Point) = _
    simp [scale, map_ofNat]
  rw [w]
  fin_cases l
  · change (-4 : ℤ) • (1 : AddMonoid.End W.Point) + (3 : ℤ) • incl j = incl (-4+3*j)
    simp [scale, map_ofNat]
  · change (1 : AddMonoid.End W.Point) = incl 1
    exact (map_one incl).symm
  · change (-4 : ℤ) • (1 : AddMonoid.End W.Point) - (3 : ℤ) • incl j = incl (-4-3*j)
    simp [scale, map_ofNat]
  · change (-13 : ℤ) • (1 : AddMonoid.End W.Point) +
      (3 : ℤ) • (incl (2*ζ+1) * incl j) = incl (-13+3*((2*ζ+1)*j))
    simp [scale, map_ofNat]
#print axioms specialN7CanonicalArrow23
end Q484.Crystal.NeroFirstCopy

