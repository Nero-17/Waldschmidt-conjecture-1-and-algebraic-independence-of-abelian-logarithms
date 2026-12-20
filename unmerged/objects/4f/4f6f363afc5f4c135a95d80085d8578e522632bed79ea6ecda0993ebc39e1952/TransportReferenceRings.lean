import Q484.CrystalFull.TransportReferenceLocal
import Q484.CrystalFull.TransportPowerKillLevel
import Q484.CrystalFull.TransportIntegralReductionGlued
namespace Q484.Crystal
open Filter
universe u
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency true
theorem transport_common_special_rings {k : Type u} [CommRing k]
    (E : WeierstrassCurve.Affine k) (b : pdInfinityRing E) (e d : E.CoordinateRing)
    (m : ℕ) (ov : ReferenceOpen E b e d m) {P : Prop}
    (use : ∀ {V₁ JW₁ U₁ S₁ : Type u} [CommRing V₁] [CommRing JW₁]
  [CommRing U₁] [CommRing S₁]
  [Algebra k V₁] [Algebra k JW₁]
  [Algebra k U₁] [Algebra k S₁]
  [Algebra E.CoordinateRing JW₁] [Algebra (pdInfinityRing E) JW₁] [Algebra V₁ JW₁] [Algebra (pdAffineIntersection E) JW₁] [Algebra (pdInfinityRing E) V₁]
  [IsScalarTower k E.CoordinateRing JW₁] [IsScalarTower k (pdInfinityRing E) JW₁] [IsScalarTower k V₁ JW₁]
  [IsScalarTower k (pdAffineIntersection E) JW₁] [IsScalarTower k (pdInfinityRing E) V₁]
  [IsScalarTower E.CoordinateRing (pdAffineIntersection E) JW₁] [IsScalarTower (pdInfinityRing E) (pdAffineIntersection E) JW₁] [IsScalarTower (pdInfinityRing E) V₁ JW₁]
  [Algebra V₁ S₁] [Algebra E.CoordinateRing S₁] [Algebra U₁ S₁] [Algebra JW₁ S₁] [Algebra E.CoordinateRing U₁]
  [IsScalarTower k V₁ S₁] [IsScalarTower k E.CoordinateRing S₁] [IsScalarTower k U₁ S₁]
  [IsScalarTower k JW₁ S₁] [IsScalarTower k E.CoordinateRing U₁]
  [IsScalarTower V₁ JW₁ S₁] [IsScalarTower E.CoordinateRing JW₁ S₁] [IsScalarTower E.CoordinateRing U₁ S₁]


    [IsLocalization.Away d U₁]
    [IsLocalization.Away b V₁]
    [IsLocalization.Away ((traceFrobY E * e)*
      d) S₁], P) : P := by
  letI := traceTransportOverlapAlgebra E
  letI := trace_transport_overlap_tower E
  letI := trace_transport_overlap_localization E
  let V := Localization.Away b
  let U := Localization.Away d
  let J := Localization.Away (traceTransportOverlapMap E b)
  let S := Localization.Away (algebraMap E.CoordinateRing J d)
  obtain ⟨i,j,i₁,i₂,i₃,i₄,j₁,j₂,j₃,j₄⟩ := transport_double_rings E b e d
    (transport_open_exact E b e m ov.2.2)
  exact use (V₁:=V) (JW₁:=J) (U₁:=U) (S₁:=S)
#print axioms transport_common_special_rings
end Q484.Crystal
