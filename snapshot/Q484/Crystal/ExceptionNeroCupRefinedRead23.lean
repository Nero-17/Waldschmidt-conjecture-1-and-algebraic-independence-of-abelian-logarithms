import Q484.Crystal.ExceptionNeroCupCoprime23
import Q484.Crystal.ExceptionNeroCupN7Det
import Q484.Crystal.TraceTransportOverlapLocalization

namespace Q484.Crystal.NeroFirstCopy
universe u
variable {R : Type u} [CommRing R] (W : WeierstrassCurve.Affine R) [W.IsElliptic]
local notation "C" => pdInfinityRing W
local notation "T" => pdAffineIntersection W

set_option maxHeartbeats 6000000
theorem cupRefinedRead23 (B : C) (cop : IsCoprime (traceFrobZ W) B)
    {V S : Type u} [CommRing V] [CommRing S]
    [Algebra R V] [Algebra R S] [Algebra C V] [Algebra C S]
    [Algebra T S] [Algebra V S] [IsScalarTower R T S] [IsScalarTower R V S]
    [IsScalarTower C T S] [IsScalarTower C V S]
    [IsLocalization.Away (B * pdInfinityFz W (traceFrobT W) (traceFrobZ W)) V]
    [IsLocalization.Away (traceFrobZ W * (B * pdInfinityFz W (traceFrobT W) (traceFrobZ W))) S] :
    ∃ d : Derivation R T T,
      (∀ x, (traceTransportBasis W).transportResidue (d x) = 0) ∧
      (traceTransportBasis W).transportResidue (pdInfZ W T * d (pdLocY W T)) = -3 ∧
      ∀ (δ : Derivation R S S) (δV : Derivation R V V),
      (∀ x, δ (algebraMap T S x) = algebraMap T S (d x)) →
      (∀ v, δ (algebraMap V S v) = algebraMap V S (δV v)) →
      ∃ F : S →ₗ[R] R,
        (∀ x, F (algebraMap T S x) = (traceTransportBasis W).transportResidue x) ∧
        (∀ v, F (algebraMap V S v) = 0) ∧ (∀ z, F (δ z) = 0) ∧
        F (algebraMap T S (traceTransportBasis W).η.val.2) = 1 ∧
        F (algebraMap T S (pdInfZ W T * d (pdLocY W T))) = -3 := by
  letI : IsLocalization.Away (traceFrobZ W) T := trace_transport_overlap_localization W
  obtain ⟨d,_,_,_,_,_,_,_,_,ex,ord,_⟩ := transport_curve_canonical_generator W
  refine ⟨d,ex,ord,?_⟩
  intro δ δV hi hj
  have vanish (x : C) : (traceTransportBasis W).transportResidue (algebraMap C T x) = 0 := by
    simpa only [map_zero,zero_sub,map_neg,neg_eq_zero] using
      (traceTransportBasis W).transport_residue_boundary (0,x)
  obtain ⟨F,ri,rj,exactD,_⟩ := cupInfinitySplit23 W B cop
    (traceTransportBasis W).transportResidue vanish δ d δV hi hj ex
  exact ⟨F,ri,rj,exactD,(ri _).trans (traceTransportBasis W).transport_residue_eta,
    (ri _).trans ord⟩

#print axioms cupRefinedRead23
end Q484.Crystal.NeroFirstCopy
