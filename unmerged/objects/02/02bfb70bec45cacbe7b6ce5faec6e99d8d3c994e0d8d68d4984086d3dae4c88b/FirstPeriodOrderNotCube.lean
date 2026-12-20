import Q484.MixedSlots.FirstPeriodVeluParameter

namespace Q484.MixedSlots
open Q484.Crystal HahnSeries WeierstrassCurve.Affine
variable {L H : Type*} [Field L] [DecidableEq L] [Fintype H] [Zero H]
    {V W : WeierstrassCurve.Affine L} [V.IsElliptic] [W.IsElliptic]
    [DecidableEq V.FunctionField] [DecidableEq W.FunctionField]

variable [CharP V.FunctionField 3]

theorem firstPeriodOrderNotCube (A : TraceAtlas V) (shift : H → V.Point)
    (hzero : shift 0 = 0) (hne : ∀ h, h ≠ 0 → shift h ≠ 0)
    (c : L) (p : W.FunctionField →ₐ[L] V.FunctionField)
    (hx : p (traceGenericX W) = (∑ h, A.τ (shift h) (traceGenericX V)) -
        algebraMap L V.FunctionField c)
    (hy : p (traceGenericY W) = ∑ h, A.τ (shift h) (traceGenericY V)) :
    p (-traceGenericX W / traceGenericY W) ∉ (frobenius V.FunctionField 3).fieldRange := by
  have hz := firstPeriodVeluParameter (W := W) A shift hzero hne c p hx hy
  rintro ⟨x,hx₃⟩
  change x ^ 3 = p (-traceGenericX W / traceGenericY W) at hx₃
  rw [← hx₃, map_pow] at hz
  have hn : A.F 0 x ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : (3 : ℕ) ≠ 0), order_zero] at hz
    omega
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two,
    HahnSeries.order_mul (mul_ne_zero hn hn) hn, HahnSeries.order_mul hn hn] at hz
  omega

#print axioms firstPeriodOrderNotCube
end Q484.MixedSlots
