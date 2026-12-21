import Q484.Crystal.ExceptionNeroCupN7Local
import Q484.CrystalFull.TransportCanonicalGenerator

namespace Q484.Crystal.NeroFirstCopy
open WeierstrassCurve
universe u
variable {R : Type u} [CommRing R] (W : WeierstrassCurve.Affine R) [W.IsElliptic]
local notation "U" => WeierstrassCurve.Affine.CoordinateRing W
local notation "V" => pdInfinityRing W
local notation "T" => pdAffineIntersection W

set_option maxHeartbeats 5000000
theorem cupN7_origin {I : Ideal T} {J : Ideal R} (h : DividedPowers I) (g : DividedPowers J)
    (hg : g.IsDPMorphism h (algebraMap R T)) (nil : ∀ t ∈ I, IsNilpotent t) :
    ∃ δ : Derivation R T T,
      (∀ t, (traceTransportBasis W).transportResidue (δ t) = 0) ∧
      (traceTransportBasis W).transportResidue (pdInfZ W T * δ (pdLocY W T)) = -3 ∧
      ∀ (r s : T), r*s = 1 → ∀ (a : Uˣ) (c : Vˣ),
        r * algebraMap V T (c : V) - pdLocY W T * algebraMap U T (a : U) ∈
          J.map (algebraMap R T) →
        (traceTransportBasis W).transportResidue (s * δ r) = -3 := by
  obtain ⟨δ,ω,v,_,left,right,glue,normal,_,ex,ord,_⟩ :=
    transport_curve_canonical_generator W
  refine ⟨δ,ex,ord,?_⟩
  intro r s hr a c cong
  obtain ⟨_,hy⟩ := trace_transport_overlap_coordinates W
  exact (cupN7_local (traceTransportBasis W) δ ex ω v left right glue normal
    h g hg nil (pdLocY W T) (pdInfZ W T) r s hy hr a c cong).trans ord

end Q484.Crystal.NeroFirstCopy
