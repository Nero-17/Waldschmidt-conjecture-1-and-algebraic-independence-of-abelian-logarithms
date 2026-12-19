import Q484.Crystal.ExceptionNeroCupRefinedRead23
import Q484.CrystalFull.TransportRefine

namespace Q484.Crystal.NeroFirstCopy
open KaehlerDifferential
universe u
variable {R : Type u} [CommRing R]

theorem cupLocalSpan23 {A : Type u} [CommRing A] [Algebra R A]
    (L : Type u) [CommRing L] [Algebra R L] [Algebra A L] [IsScalarTower R A L]
    (M : Submonoid A) [IsLocalization M L] (ω : Ω[A⁄R])
    (gen : Function.Surjective fun x : A => x • ω) :
    Function.Surjective fun t : L => t • KaehlerDifferential.map R R A L ω := by
  intro z
  obtain ⟨⟨m,s⟩,hs⟩ := IsLocalizedModule.surj M (KaehlerDifferential.map R R A L) z
  obtain ⟨b,rfl⟩ := gen m
  change s.val • z = KaehlerDifferential.map R R A L (b • ω) at hs
  rw [map_smul,← algebraMap_smul L s.val,← algebraMap_smul L b] at hs
  obtain ⟨a,ha⟩ := IsLocalization.map_units L s
  refine ⟨↑a⁻¹ * algebraMap A L b,?_⟩
  change ↑a = algebraMap A L s.val at ha
  change (↑a⁻¹ * algebraMap A L b) • KaehlerDifferential.map R R A L ω = z
  rw [mul_smul,← hs,← ha,← mul_smul,Units.inv_mul,one_smul]

variable (W : WeierstrassCurve.Affine R) [W.IsElliptic]
local notation "C" => pdInfinityRing W
local notation "T" => pdAffineIntersection W
local notation "μ" => KaehlerDifferential.map R R

set_option maxHeartbeats 8000000
theorem cupExtend23 (B : C) (cop : IsCoprime (traceFrobZ W) B)
    {V S : Type u} [CommRing V] [CommRing S]
    [Algebra R V] [Algebra R S] [Algebra C V] [Algebra C S]
    [Algebra T S] [Algebra V S] [IsScalarTower R T S] [IsScalarTower R V S]
    [IsScalarTower C T S] [IsScalarTower C V S] [IsScalarTower R C V] [IsScalarTower R C S]
    [IsLocalization.Away (B * pdInfinityFz W (traceFrobT W) (traceFrobZ W)) V]
    [IsLocalization.Away (traceFrobZ W * (B * pdInfinityFz W (traceFrobT W) (traceFrobZ W))) S]
    [IsLocalization.Away (algebraMap C T (B * pdInfinityFz W (traceFrobT W) (traceFrobZ W))) S] :
    ∃ (d : Derivation R T T) (δ : Derivation R S S) (F : S →ₗ[R] R),
      (∀ x, δ (algebraMap T S x) = algebraMap T S (d x)) ∧
      (∀ v, ∃ w, δ (algebraMap V S v) = algebraMap V S w) ∧
      (∀ x, F (algebraMap T S x) = (traceTransportBasis W).transportResidue x) ∧
      (∀ v, F (algebraMap V S v) = 0) ∧ (∀ z, F (δ z) = 0) ∧
      F (algebraMap T S (traceTransportBasis W).η.val.2) = 1 ∧
      F (algebraMap T S (pdInfZ W T * d (pdLocY W T))) = -3 := by
  letI : IsLocalization.Away (traceFrobZ W) T := trace_transport_overlap_localization W
  let c := B * pdInfinityFz W (traceFrobT W) (traceFrobZ W)
  obtain ⟨d,ω,v,_,_,gen,glue,normal,span,ex,ord,_⟩ := transport_curve_canonical_generator W
  rw [glue] at normal span
  have compat : μ T S (μ C T v) = μ V S (μ C V v) :=
    (transport_forms_comp R C T S v).trans (transport_forms_comp R C V S v).symm
  let M := Submonoid.powers (algebraMap C T c)
  obtain ⟨δ,hδ,_,right⟩ := transport_overlap_derivation M (μ C T v) (μ C V v) d normal
    (cupLocalSpan23 T (Submonoid.powers (traceFrobZ W)) v gen)
    (cupLocalSpan23 V (Submonoid.powers c) v gen) compat
  have hi (x : T) : δ (algebraMap T S x) = algebraMap T S (d x) := by
    apply trace_basis_overlap S M d (μ C T v) normal
    change δ (algebraMap T S x) • μ T S (μ C T v) = algebraMap T S (d x) • μ T S (μ C T v)
    rw [hδ,algebraMap_smul,← map_smul,span,KaehlerDifferential.map_D]
  have vanish (x : C) : (traceTransportBasis W).transportResidue (algebraMap C T x) = 0 := by
    simpa only [map_zero,zero_sub,map_neg,neg_eq_zero] using
      (traceTransportBasis W).transport_residue_boundary (0,x)
  obtain ⟨F,ri,rj,_,_⟩ := cupInfinitySplit23 W B cop
    (traceTransportBasis W).transportResidue vanish (0 : Derivation R S S)
    (0 : Derivation R T T) (0 : Derivation R V V) (by simp) (by simp) (by simp)
  refine ⟨d,δ,F,hi,right,ri,rj,?_,(ri _).trans (traceTransportBasis W).transport_residue_eta,
    (ri _).trans ord⟩
  intro z
  obtain ⟨x,y,h⟩ := cech_surjective (traceFrobZ W) c (cupInfinityCoprime23 W B cop)
    (IsScalarTower.toAlgHom C T S) (IsScalarTower.toAlgHom C V S) z
  obtain ⟨w,hw⟩ := right y
  change algebraMap T S x - algebraMap V S y = z at h
  rw [← h,map_sub,hi,hw,map_sub,ri,rj,ex,sub_zero]

#print axioms cupLocalSpan23
#print axioms cupExtend23
end Q484.Crystal.NeroFirstCopy
