import Q484.MixedSlots.FirstPeriodVeluOrders

namespace Q484.MixedSlots
open Q484.Crystal HahnSeries WeierstrassCurve.Affine

variable {L H : Type*} [Field L] [DecidableEq L] [Fintype H] [Zero H]
    {V W : WeierstrassCurve.Affine L} [V.IsElliptic] [W.IsElliptic]
    [DecidableEq V.FunctionField] [DecidableEq W.FunctionField]

private theorem veluParameterOrder (x y : LaurentSeries L)
    (hx : x.order = -2) (hy : y.order = -3) : (-x / y).order = 1 := by
  have nx : x ≠ 0 := by intro e; rw [e,order_zero] at hx; omega
  have ny : y ≠ 0 := by intro e; rw [e,order_zero] at hy; omega
  have diff := order_mul (div_ne_zero (neg_ne_zero.mpr nx) ny) ny
  rw [div_mul_cancel₀ _ ny,order_neg,hx,hy] at diff
  omega

theorem firstPeriodVeluParameter (A : TraceAtlas V) (shift : H → V.Point)
    (hzero : shift 0 = 0) (hne : ∀ h, h ≠ 0 → shift h ≠ 0)
    (c : L) (p : W.FunctionField →ₐ[L] V.FunctionField)
    (hx : p (traceGenericX W) = (∑ h, A.τ (shift h) (traceGenericX V)) -
        algebraMap L V.FunctionField c)
    (hy : p (traceGenericY W) = ∑ h, A.τ (shift h) (traceGenericY V)) :
    (A.F 0 (p (-traceGenericX W / traceGenericY W))).order = 1 := by
  obtain ⟨ox,oy⟩ := firstPeriodVeluOrders (W := W) A shift hzero hne c p hx hy
  rw [map_div₀,map_neg,map_div₀,map_neg]
  exact veluParameterOrder _ _ ox oy

theorem firstPeriodVeluParameterActual [IsAlgClosed L] [Infinite L]
    (A : TraceAtlas V) (B : TraceAtlas W) (q : V.Point →+ W.Point) [Finite q.ker]
    (shift : H → V.Point) (hzero : shift 0 = 0) (hne : ∀ h, h ≠ 0 → shift h ≠ 0)
    (c : L) (coords : ∀ y, y ∉ Set.range shift →
      affineCoords W (q y) false = (∑ h, affineCoords V (y + shift h) false) - c ∧
      affineCoords W (q y) true = ∑ h, affineCoords V (y + shift h) true) :
    ∃ p : W.FunctionField →ₐ[L] V.FunctionField, tracePullEval A q p ∧
      (A.F 0 (p (-traceGenericX W / traceGenericY W))).order = 1 := by
  obtain ⟨p,ev,hx,hy⟩ := firstPeriodVeluPull A B q shift c coords
  exact ⟨p,ev,firstPeriodVeluParameter (W := W) A shift hzero hne c p hx hy⟩

#print axioms firstPeriodVeluParameter
#print axioms firstPeriodVeluParameterActual
end Q484.MixedSlots
