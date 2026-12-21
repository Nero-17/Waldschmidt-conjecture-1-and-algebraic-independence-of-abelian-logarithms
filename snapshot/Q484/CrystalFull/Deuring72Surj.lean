import Q484.Crystal.TraceChangeRational

namespace Q484.Crystal
open WeierstrassCurve

theorem deuring72_surj {k : Type*} [Field k] [DecidableEq k] [IsAlgClosed k] [Infinite k]
    (E : WeierstrassCurve k) [E.IsElliptic] (v : VariableChange k)
    (F : WeierstrassCurve k) (h : v • E = F) :
    Function.Surjective (traceChangeTo E v F h) := by
  subst F
  intro p
  cases p with
  | zero => exact ⟨0, rfl⟩
  | some x y hp =>
    let a := (v.u : k)^2 * x + v.r
    let b := (v.u : k)^3 * y + v.s * (a - v.r) + v.t
    have hx : traceChangeX v a = x := by
      unfold traceChangeX a
      rw [add_sub_cancel_right, ← mul_assoc, ← mul_pow, v.u.inv_mul, one_pow, one_mul]
    have hy : traceChangeY v a b = y := by
      unfold traceChangeY b
      rw [show (v.u : k)^3 * y + v.s * (a - v.r) + v.t - v.s * (a - v.r) - v.t =
        (v.u : k)^3 * y by ring, ← mul_assoc, ← mul_pow, v.u.inv_mul, one_pow, one_mul]
    have hn : E.toAffine.Nonsingular a b :=
      (trace_change_iff E v a b).mp (by rw [hx,hy]; exact hp)
    refine ⟨.some a b hn, ?_⟩
    change WeierstrassCurve.Affine.Point.some _ _ ((trace_change_iff E v a b).mpr hn) =
      WeierstrassCurve.Affine.Point.some x y hp
    congr 1

end Q484.Crystal
