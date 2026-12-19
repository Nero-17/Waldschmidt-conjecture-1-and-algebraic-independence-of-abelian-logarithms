import Q484.Crystal.TraceSepFactor
import Q484.MixedSlots.FirstPeriodVeluParameter

namespace Q484.MixedSlots
open Q484.Crystal HahnSeries WeierstrassCurve.Affine

variable {L : Type*} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
    {V W : WeierstrassCurve.Affine L} [V.IsElliptic] [W.IsElliptic]
    [DecidableEq V.FunctionField] [DecidableEq W.FunctionField]

theorem firstPeriodVeluFiberOrder (A : TraceAtlas V) (B : TraceAtlas W)
    (q : V.Point →+ W.Point) [Finite q.ker] (p : W.FunctionField →ₐ[L] V.FunctionField)
    (ep : tracePullEval A q p)
    (ht : (A.F 0 (p (-traceGenericX W / traceGenericY W))).order = 1)
    (hy : (A.F 0 (p (1 / traceGenericY W))).order = 3) :
    ∀ i : q.ker, (A.F i.val (p (-traceGenericX W / traceGenericY W))).order = 1 ∧
      (A.F i.val (p (1 / traceGenericY W))).order = 3 := by
  intro i
  have same (z : W.FunctionField) : A.F i.val (p z) = A.F 0 (p z) := by
    have h := A.translate 0 i.val (p z)
    have hi : q i.val = 0 := i.property
    rw [zero_add,trace_pull_translate A B q p ep,hi,B.zero] at h
    exact h.symm
  rw [same,same]
  exact ⟨ht,hy⟩

theorem firstPeriodVeluFiberActual {H : Type*} [Fintype H] [Zero H]
    (A : TraceAtlas V) (B : TraceAtlas W)
    (q : V.Point →+ W.Point) [Finite q.ker] (shift : H → V.Point)
    (hzero : shift 0 = 0) (hne : ∀ h, h ≠ 0 → shift h ≠ 0)
    (c : L) (coords : ∀ y, y ∉ Set.range shift →
      affineCoords W (q y) false = (∑ h, affineCoords V (y + shift h) false) - c ∧
      affineCoords W (q y) true = ∑ h, affineCoords V (y + shift h) true) :
    ∃ p : W.FunctionField →ₐ[L] V.FunctionField, tracePullEval A q p ∧
      ∀ i : q.ker, (A.F i.val (p (-traceGenericX W / traceGenericY W))).order = 1 ∧
        (A.F i.val (p (1 / traceGenericY W))).order = 3 := by
  obtain ⟨p,ep,hx,hy⟩ := firstPeriodVeluPull A B q shift c coords
  refine ⟨p,ep,firstPeriodVeluFiberOrder A B q p ep
    (firstPeriodVeluParameter (W := W) A shift hzero hne c p hx hy) ?_⟩
  have oy := (firstPeriodVeluOrders (W := W) A shift hzero hne c p hx hy).2
  rw [map_div₀,map_one,map_div₀,map_one]
  have ny : A.F 0 (p (traceGenericY W)) ≠ 0 := by
    intro e
    rw [e,order_zero] at oy
    omega
  have h := order_mul (div_ne_zero (one_ne_zero : (1 : LaurentSeries L) ≠ 0) ny) ny
  rw [div_mul_cancel₀ _ ny,order_one,oy] at h
  omega

#print axioms firstPeriodVeluFiberOrder
#print axioms firstPeriodVeluFiberActual
end Q484.MixedSlots
