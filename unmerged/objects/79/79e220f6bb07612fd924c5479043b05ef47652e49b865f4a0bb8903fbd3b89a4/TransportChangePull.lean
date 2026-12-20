import Q484.CrystalFull.TransportChangeLocalization
import Q484.CrystalFull.TransportChangeDiagram
import Q484.Crystal.TraceTransportRealizedMaps

namespace Q484.Crystal
open WeierstrassCurve
universe u
variable {R : Type u} [CommRing R] (E : WeierstrassCurve R) (v : VariableChange R)
set_option maxHeartbeats 1800000
noncomputable section

abbrev transportH1 (A : WeierstrassCurve R) :=
  (curveCech R A.toAffine.CoordinateRing (pdInfinityRing A.toAffine)
    (pdAffineIntersection A.toAffine)).homology

local notation "B" => WeierstrassCurve.Affine.CoordinateRing (WeierstrassCurve.toAffine E)
local notation "C" => pdInfinityRing (WeierstrassCurve.toAffine E)
local notation "TT" => pdAffineIntersection (WeierstrassCurve.toAffine E)
local notation "a" => traceFrobZ (WeierstrassCurve.toAffine E)
local notation "b" => transportChangeDen E v
local notation "V" => Localization.Away (transportChangeDen E v)
local notation "S" => Localization.Away (algebraMap C TT (transportChangeDen E v))

def transportVariablePull : transportH1 (v • E) →ₗ[R] transportH1 E := by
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
  exact (curveCechForms R B C TT).symm.toLinearMap.comp
    (refineMap.symm.toLinearMap.comp ((curveCechForms R B V S).toLinearMap.comp pull))

end
end Q484.Crystal

