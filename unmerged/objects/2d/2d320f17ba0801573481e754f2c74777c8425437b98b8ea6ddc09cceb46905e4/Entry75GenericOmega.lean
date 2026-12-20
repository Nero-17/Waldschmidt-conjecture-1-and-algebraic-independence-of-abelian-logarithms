import Q484.JointCrystal.Entry75SecondForm
import Q484.Crystal.TraceTransportAffineCancel
namespace Q484.JointCrystal
open Q484.Crystal KaehlerDifferential
set_option maxHeartbeats 2400000
variable {F : Type*} [Field F] [CharZero F] (E : WeierstrassCurve F) [E.IsElliptic]
local notation "W" => E.toAffine
local notation "κ" => E.toAffine.FunctionField
local notation "cY" => (2*traceGenericY W + algebraMap F κ E.a₁*traceGenericX W + algebraMap F κ E.a₃)
theorem entry75GenericOmega :
    cY ≠ 0 ∧ cY • transportGenericForm W (1,0) = D F κ (traceGenericX W) := by
  let c := 2*traceFrobY W + algebraMap F E.toAffine.CoordinateRing E.a₁*traceFrobX W +
    algebraMap F E.toAffine.CoordinateRing E.a₃
  have hc : algebraMap E.toAffine.CoordinateRing κ c = cY := by
    unfold c
    rw [map_add,map_add,map_mul,map_ofNat,map_mul,← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
    rfl
  rw [← hc]
  constructor
  · intro h
    have he : c = 0 := IsFractionRing.injective E.toAffine.CoordinateRing κ (h.trans (map_zero _).symm)
    apply one_ne_zero (α := E.toAffine.CoordinateRing)
    apply trace_transport_affine_cancel W
    change c*1 = c*0
    rw [he,zero_mul,zero_mul]
  · let P := traceTransportBasis W
    let φ := KaehlerDifferential.map F F E.toAffine.CoordinateRing κ
    have dx : D F E.toAffine.CoordinateRing (traceFrobX W) = c • P.ω.val.1.1 :=
      (Classical.choose_spec (trace_transport_long_basis W (trace_transport_curve_gap W))).1
    change algebraMap E.toAffine.CoordinateRing κ c •
      φ ((1:F) • P.ω.val.1.1 + (0:F) • P.η.val.1.1) = _
    rw [one_smul,zero_smul,add_zero,algebraMap_smul,← map_smul,← dx]
    exact KaehlerDifferential.map_D F F E.toAffine.CoordinateRing κ (traceFrobX W)

theorem entry75PullOmega (u : κ →ₐ[F] κ) (t : F)
    (dx : D F κ (u (traceGenericX W)) = u cY • (t • transportGenericForm W (1,0))) :
    pdPull u (transportGenericForm W (1,0)) = t • transportGenericForm W (1,0) := by
  obtain ⟨hne,h⟩ := entry75GenericOmega E
  apply sub_eq_zero.mp
  apply (smul_eq_zero.mp (show u cY • (pdPull u (transportGenericForm W (1,0)) -
    t • transportGenericForm W (1,0)) = 0 by
      rw [smul_sub,← pdPull_smul,h,pdPull_D,dx,sub_self])).resolve_left ((map_ne_zero u).mpr hne)

#print axioms entry75GenericOmega
#print axioms entry75PullOmega
end Q484.JointCrystal


