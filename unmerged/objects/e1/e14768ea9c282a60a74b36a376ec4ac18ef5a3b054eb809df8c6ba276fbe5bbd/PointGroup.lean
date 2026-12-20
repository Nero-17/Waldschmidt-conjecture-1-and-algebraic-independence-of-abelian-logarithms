import Q484.HeightDisk.LongPoint

namespace Q484.HeightDisk
open WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {K : Type} [NormedField K] [CharZero K]
    (E : WeierstrassCurve K) [E.IsElliptic] (W T : PowerSeries K)
set_option maxHeartbeats 1200000

def longGroupPoint (q : K) : E.toAffine.Point :=
  if h : q ≠ 0 ∧ E.toAffine.Equation (longPointX E W T q) (longPointY E W T q)
  then .some _ _ (equation_iff_nonsingular.mp h.2) else 0

@[simp] theorem longGroupPoint_zero : longGroupPoint E W T 0 = 0 := by
  simp [longGroupPoint]

theorem longGroupPoint_some (q : K) (hq : q ≠ 0)
    (he : E.toAffine.Equation (longPointX E W T q) (longPointY E W T q)) :
    longGroupPoint E W T q = .some _ _ (equation_iff_nonsingular.mp he) := by
  exact dif_pos (And.intro hq he)

def longShortX (q : K) := longPointX E W T q + E.b₂ / 12
def longShortY (q : K) := 2 * longPointY E W T q + E.a₁ * longPointX E W T q + E.a₃

theorem shortChordPoint {x y u v z w : K}
    (a : E.toAffine.Nonsingular x y) (b : E.toAffine.Nonsingular u v)
    (c : E.toAffine.Nonsingular z w) (hx : x ≠ u)
    (m : K)
    (hm : m = ((2*y + E.a₁*x + E.a₃) - (2*v + E.a₁*u + E.a₃)) /
      ((x + E.b₂/12) - (u + E.b₂/12)))
    (hX : z + E.b₂/12 = m^2/4 - (x + E.b₂/12) - (u + E.b₂/12))
    (hY : 2*w + E.a₁*z + E.a₃ = -(2*y + E.a₁*x + E.a₃) +
      m*((x + E.b₂/12) - (z + E.b₂/12))) :
    Point.some _ _ a + Point.some _ _ b = Point.some _ _ c := by
  have hsl : E.toAffine.slope x u y v = (m - E.a₁)/2 := by
    rw [slope_of_X_ne hx,hm,add_sub_add_right_eq_sub]
    have hd := sub_ne_zero.mpr hx
    try push_cast
    field_simp
    ring_nf <;> simp_all
  have hz : E.toAffine.addX x u ((m - E.a₁)/2) = z := by
    simp only [addX, WeierstrassCurve.b₂] at hX ⊢
    linear_combination -hX
  rw [Point.add_of_X_ne hx,Point.some.injEq,hsl]
  refine ⟨hz,?_⟩
  simp only [addY,negAddY,negY,hz]
  linear_combination -hY/2

theorem longGroupPoint_add (q r : K) (hq : q ≠ 0) (hr : r ≠ 0) (hs : q+r ≠ 0)
    (eq : E.toAffine.Equation (longPointX E W T q) (longPointY E W T q))
    (er : E.toAffine.Equation (longPointX E W T r) (longPointY E W T r))
    (es : E.toAffine.Equation (longPointX E W T (q+r)) (longPointY E W T (q+r)))
    (hx : longPointX E W T q ≠ longPointX E W T r)
    (hX : longShortX E W T (q+r) =
      ((longShortY E W T q - longShortY E W T r) /
      (longShortX E W T q - longShortX E W T r))^2/4 - longShortX E W T q - longShortX E W T r)
    (hY : longShortY E W T (q+r) = -longShortY E W T q +
      ((longShortY E W T q - longShortY E W T r) /
      (longShortX E W T q - longShortX E W T r)) *
      (longShortX E W T q - longShortX E W T (q+r))) :
    longGroupPoint E W T q + longGroupPoint E W T r = longGroupPoint E W T (q+r) := by
  rw [longGroupPoint_some E W T q hq eq,longGroupPoint_some E W T r hr er,
    longGroupPoint_some E W T _ hs es]
  exact shortChordPoint E _ _ _ hx _ rfl hX hY

#print axioms longGroupPoint_add
end
end Q484.HeightDisk
