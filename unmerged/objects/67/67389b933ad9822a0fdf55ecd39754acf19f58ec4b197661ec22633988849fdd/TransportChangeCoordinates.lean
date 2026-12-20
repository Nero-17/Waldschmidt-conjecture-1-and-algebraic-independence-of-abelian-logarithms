import Q484.CrystalFull.TransportChangePull
import Q484.CrystalFull.TransportChangeOmega
import Q484.CrystalFull.TransportRefineRead

namespace Q484.Crystal
open WeierstrassCurve
universe u
variable {R : Type u} [CommRing R] (E : WeierstrassCurve R) (v : VariableChange R)
set_option maxHeartbeats 1800000
noncomputable section

local notation "B" => WeierstrassCurve.Affine.CoordinateRing (WeierstrassCurve.toAffine E)
local notation "C" => pdInfinityRing (WeierstrassCurve.toAffine E)
local notation "TT" => pdAffineIntersection (WeierstrassCurve.toAffine E)
local notation "a" => traceFrobZ (WeierstrassCurve.toAffine E)
local notation "b" => transportChangeDen E v
local notation "V" => Localization.Away (transportChangeDen E v)
local notation "S" => Localization.Away (algebraMap C TT (transportChangeDen E v))

theorem transport_change_coordinates [Algebra ℚ R] [E.IsElliptic] (p : R × R) :
    transportVariablePull E v ((traceTransportBasis (v • E).toAffine).equiv p) =
      (traceTransportBasis E.toAffine).equiv
        (p.1 * ↑v.u + p.2 * ↑v.u⁻¹ * v.r, p.2 * ↑v.u⁻¹) := by
  letI : IsLocalization.Away a TT := trace_transport_overlap_localization E.toAffine
  let spec := transport_change_localization (R := R) (T := TT) a b
  letI : Algebra V S := Classical.choose spec
  haveI : IsScalarTower R V S := (Classical.choose_spec spec).1
  haveI : IsScalarTower C V S := (Classical.choose_spec spec).2.1
  haveI : IsLocalization.Away (algebraMap C V a) S := (Classical.choose_spec spec).2.2.1
  haveI : IsLocalization.Away (a*b) S := (Classical.choose_spec spec).2.2.2
  let F := transport_change_diagram E v V S
  let f := Classical.choose F
  let G := Classical.choose_spec F
  let g := Classical.choose G
  let H := Classical.choose_spec G
  let h := Classical.choose H
  have glue := (Classical.choose_spec H).2.2
  let pull : transportH1 (v • E) →ₗ[R] (curveCech R B V S).homology :=
    traceScalarHomologyOfMaps R f g h glue.1 glue.2
  let refineMap := transportRefine R B C TT V S a b (transport_change_coprime E v)
  let P := traceTransportBasis (v • E).toAffine
  let Q := traceTransportBasis E.toAffine
  let q := Q.equiv.symm (transportVariablePull E v (P.equiv p))
  have eq : curveCechForms R B V S (pull (P.equiv p)) =
      refineMap (curveCechForms R B C TT (Q.equiv q)) := by
    unfold q
    rw [LinearEquiv.apply_symm_apply]
    change _ = refineMap (curveCechForms R B C TT ((curveCechForms R B C TT).symm
      (refineMap.symm (curveCechForms R B V S (pull (P.equiv p))))))
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  obtain ⟨x,hx⟩ := transport_refine_read a b (transport_change_coprime E v)
    P Q f g h glue.1 glue.2 p q eq
  have coord := transport_change_vector E v f (Classical.choose_spec H).1
    (Classical.choose_spec H).2.1 p q x hx
  exact (Q.equiv.apply_symm_apply _).symm.trans (congrArg Q.equiv coord)

end
end Q484.Crystal
