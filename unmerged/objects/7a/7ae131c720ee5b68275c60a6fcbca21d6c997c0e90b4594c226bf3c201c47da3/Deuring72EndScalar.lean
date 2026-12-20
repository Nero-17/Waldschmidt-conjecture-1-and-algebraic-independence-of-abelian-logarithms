import Q484.Crystal.TraceEndRing
import Q484.Crystal.TraceTwoAuto
import Q484.Crystal.TraceRationalFinite
import Q484.Crystal.TraceKernelFaithful
import Q484.Crystal.TracePointMap
import Q484.Crystal.InfPoints

namespace Q484.CrystalFull
open Q484.Crystal

set_option maxHeartbeats 1200000 in
theorem deuring72_end_scalar {K : Type*} [Field K] [DecidableEq K]
    [IsAlgClosed K] [CharZero K] (E : WeierstrassCurve K) [E.IsElliptic]
    (L : Type*) [Field L] [Algebra K L] [DecidableEq L] [IsAlgClosed L] [CharZero L]
    (b : AddMonoid.End (E.map (algebraMap K L)).toAffine.Point)
    (hb : TraceRationalMap b) (m : ℤ)
    (h : ∀ x, b (traceKernelPointHom E L x) = m • traceKernelPointHom E L x) :
    b = (m : AddMonoid.End (E.map (algebraMap K L)).toAffine.Point) := by
  classical
  let V := (E.map (algebraMap K L)).toAffine
  let S := traceEndRing V
  have scalar : (m : AddMonoid.End V.Point) ∈ S := by
    rw [← map_intCast S.subtype m]
    exact (m : ↥S).property
  have rat : TraceRationalMap (b - (m : AddMonoid.End V.Point)) :=
    S.sub_mem (show b ∈ S from hb) scalar
  by_contra hn
  haveI := trace_rational_finite _ rat (sub_ne_zero.mpr hn)
    (trace_two_surjective_auto V)
  let f : E.toAffine.Point → (b - (m : AddMonoid.End V.Point)).ker := fun x =>
    ⟨traceKernelPointHom E L x, by
      change b (traceKernelPointHom E L x) -
        (m : AddMonoid.End V.Point) (traceKernelPointHom E L x) = 0
      rw [h x, AddMonoid.End.intCast_apply, sub_self]⟩
  have inj : Function.Injective f := by
    intro x y e
    have eq : traceKernelPointHom E L x = traceKernelPointHom E L y := congrArg Subtype.val e
    rw [traceKernelPointHom_apply, traceKernelPointHom_apply] at eq
    exact trace_kernel_point_injective E L eq
  haveI : Infinite E.toAffine.Point := infinite_affine_points E.toAffine
  haveI : Finite E.toAffine.Point := Finite.of_injective f inj
  exact not_finite E.toAffine.Point

end Q484.CrystalFull

