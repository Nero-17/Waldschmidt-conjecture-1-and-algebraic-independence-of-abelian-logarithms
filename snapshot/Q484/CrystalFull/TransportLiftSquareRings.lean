import Q484.CrystalFull.TransportChangeLocalization
import Q484.CrystalFull.TransportLiftSquareCommon
namespace Q484.Crystal
universe u
variable {R : Type u} [CommRing R]
set_option maxHeartbeats 2400000
open scoped Classical

theorem transport_double_rings (W : WeierstrassCurve.Affine R)
    (b : pdInfinityRing W) (e d : W.CoordinateRing)
    (h : IsLocalization.Away (traceFrobY W * e)
      (Localization.Away (traceTransportOverlapMap W b))) :
    letI := traceTransportOverlapAlgebra W
    letI := trace_transport_overlap_tower W
    let a := traceFrobZ W
    let c := traceFrobY W * e
    let V := Localization.Away b
    let J := Localization.Away (traceTransportOverlapMap W b)
    let U := Localization.Away d
    let S := Localization.Away (algebraMap W.CoordinateRing J d)
    ∃ i : Algebra V J, letI := i
      ∃ j : Algebra U S, letI := j
        IsScalarTower R V J ∧ IsScalarTower (pdInfinityRing W) V J ∧
        IsLocalization.Away (algebraMap (pdInfinityRing W) V a) J ∧
        IsLocalization.Away (a*b) J ∧
        IsScalarTower R U S ∧ IsScalarTower W.CoordinateRing U S ∧
        IsLocalization.Away (algebraMap W.CoordinateRing U c) S ∧
        IsLocalization.Away (c*d) S := by
  letI := traceTransportOverlapAlgebra W
  letI := trace_transport_overlap_tower W
  letI := trace_transport_overlap_localization W
  let J := Localization.Away (traceTransportOverlapMap W b)
  obtain ⟨i,i1,i2,i3,i4⟩ := transport_change_localization (R:=R)
    (T:=pdAffineIntersection W) (traceFrobZ W) b
  obtain ⟨j,j1,j2,j3,j4⟩ := transport_change_localization (R:=R)
    (T:=J) (traceFrobY W * e) d
  exact ⟨i,j,i1,i2,i3,i4,j1,j2,j3,j4⟩
#print axioms transport_double_rings
end Q484.Crystal
