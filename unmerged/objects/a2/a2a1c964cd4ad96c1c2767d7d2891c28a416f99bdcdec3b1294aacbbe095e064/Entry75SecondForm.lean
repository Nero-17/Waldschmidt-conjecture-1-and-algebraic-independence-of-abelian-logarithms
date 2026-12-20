import Q484.CrystalFull.TransportGenericPull
import Q484.Crystal.TraceLaurentOrigin
namespace Q484.JointCrystal
open Q484.Crystal
set_option maxHeartbeats 2400000

theorem entry75SecondForm {F : Type*} [Field F] [CharZero F]
    (E : WeierstrassCurve F) [E.IsElliptic] :
    transportGenericForm E.toAffine (-(E.b₂/12),1) =
      -(traceGenericX E.toAffine + algebraMap F E.toAffine.FunctionField (E.b₂/12)) •
        transportGenericForm E.toAffine (1,0) := by
  let W := E.toAffine
  let P := traceTransportBasis W
  let φ := KaehlerDifferential.map F F W.CoordinateRing W.FunctionField
  have eta : P.η.val.1.1 = (-traceFrobX W) • P.ω.val.1.1 := by
    obtain ⟨_,_,_,_,h⟩ := Classical.choose_spec (trace_transport_long_basis W (trace_transport_curve_gap W))
    exact congrArg (fun z => z.1.1) h
  change φ ((-(E.b₂/12)) • P.ω.val.1.1 + (1:F) • P.η.val.1.1) =
    -(traceGenericX W + algebraMap F W.FunctionField (E.b₂/12)) •
      φ ((1:F) • P.ω.val.1.1 + (0:F) • P.η.val.1.1)
  rw [one_smul,one_smul,zero_smul,add_zero,eta,map_add,
    LinearMap.map_smul_of_tower, map_smul, neg_smul, neg_smul,
    neg_smul, add_smul, algebraMap_smul, neg_add, add_comm]
  rw [← algebraMap_smul W.FunctionField (traceFrobX W)]
  rfl

#print axioms entry75SecondForm
end Q484.JointCrystal

