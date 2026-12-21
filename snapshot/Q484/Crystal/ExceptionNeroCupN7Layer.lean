import Q484.Crystal.ExceptionNeroCupN7Origin

namespace Q484.Crystal.NeroFirstCopy
open WeierstrassCurve
universe u
variable {R : Type u} [CommRing R] (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (M : WeierstrassCurve.Affine R) [M.IsElliptic]
local notation "U" => WeierstrassCurve.Affine.CoordinateRing W
local notation "V" => pdInfinityRing W
local notation "T" => pdAffineIntersection W
local notation "S" => pdAffineIntersection M

set_option maxHeartbeats 6000000
theorem cupN7_layer {I : Ideal T} {J : Ideal R} (h : DividedPowers I) (g : DividedPowers J)
    (hg : g.IsDPMorphism h (algebraMap R T)) (nil : ∀ t ∈ I, IsNilpotent t)
    (F : S →ₗ[R] R)
    (bd : ∀ b c, F (algebraMap M.CoordinateRing S b - algebraMap (pdInfinityRing M) S c) = 0)
    (r s : T) (hr : r*s = 1) (a : Uˣ) (c : Vˣ)
    (cong : r * algebraMap V T (c : V) - pdLocY W T * algebraMap U T (a : U) ∈
      J.map (algebraMap R T))
    (pull : ∀ (δ : Derivation R T T) (ε : Derivation R S S),
      (∀ t, δ t • KaehlerDifferential.map R R U T (traceTransportBasis W).ω.val.1.1 =
        KaehlerDifferential.D R T t) →
      (∀ t, ε t • KaehlerDifferential.map R R M.CoordinateRing S
        (traceTransportBasis M).ω.val.1.1 = KaehlerDifferential.D R S t) →
      (∀ t, (traceTransportBasis W).transportResidue (δ t) = 0) →
      (∀ t, (traceTransportBasis M).transportResidue (ε t) = 0) →
      (traceTransportBasis W).transportResidue (pdInfZ W T * δ (pdLocY W T)) = -3 →
      (traceTransportBasis M).transportResidue (pdInfZ M S * ε (pdLocY M S)) = -3 →
      F (pdInfZ M S * ε (pdLocY M S)) = (traceTransportBasis W).transportResidue (s * δ r)) :
    -3 * F (traceTransportBasis M).η.val.2 = -3 := by
  obtain ⟨δ,ω,v,canon,left,right,glue,normal,hδ,ex,ord,_⟩ :=
    transport_curve_canonical_generator W
  obtain ⟨ε,ωM,_,canonM,_,_,_,_,hε,exM,ordM,_⟩ := transport_curve_canonical_generator M
  obtain ⟨_,hy⟩ := trace_transport_overlap_coordinates W
  have eq := cupN7_local (traceTransportBasis W) δ ex ω v left right glue normal
    h g hg nil (pdLocY W T) (pdInfZ W T) r s hy hr a c cong
  rw [canon] at hδ
  rw [canonM] at hε
  have read := (pull δ ε hδ hε ex exM ord ordM).trans (eq.trans ord)
  rw [(traceTransportBasis M).transport_trace_class F bd _,ordM] at read
  exact read

end Q484.Crystal.NeroFirstCopy
