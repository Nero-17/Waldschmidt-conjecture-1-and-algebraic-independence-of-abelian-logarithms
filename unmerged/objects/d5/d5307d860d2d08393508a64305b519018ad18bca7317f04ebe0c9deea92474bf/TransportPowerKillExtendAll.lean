import Q484.CrystalFull.TransportPowerKillExtendAux
import Q484.CrystalFull.TransportSourceOverlap
import Q484.CrystalFull.TransportLiftSquareSource
namespace Q484.Crystal
universe u
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency true
variable {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
theorem transport_reference_extend (W : WeierstrassCurve.Affine R)
   {V JW U S : Type u} [CommRing V] [CommRing JW]
  [CommRing U] [CommRing S]
  [Algebra R V] [Algebra R JW]
  [Algebra R U] [Algebra R S]
  [Algebra W.CoordinateRing JW] [Algebra (pdInfinityRing W) JW] [Algebra V JW] [Algebra (pdAffineIntersection W) JW] [Algebra (pdInfinityRing W) V]
  [IsScalarTower R W.CoordinateRing JW] [IsScalarTower R (pdInfinityRing W) JW] [IsScalarTower R V JW]
  [IsScalarTower R (pdAffineIntersection W) JW] [IsScalarTower R (pdInfinityRing W) V]
  [IsScalarTower W.CoordinateRing (pdAffineIntersection W) JW] [IsScalarTower (pdInfinityRing W) (pdAffineIntersection W) JW] [IsScalarTower (pdInfinityRing W) V JW]
  [Algebra V S] [Algebra W.CoordinateRing S] [Algebra U S] [Algebra JW S] [Algebra W.CoordinateRing U]
  [IsScalarTower R V S] [IsScalarTower R W.CoordinateRing S] [IsScalarTower R U S]
  [IsScalarTower R JW S] [IsScalarTower R W.CoordinateRing U]
  [IsScalarTower V JW S] [IsScalarTower W.CoordinateRing JW S] [IsScalarTower W.CoordinateRing U S]
   {V₀ JW₀ U₀ S₀ : Type u} [CommRing V₀] [CommRing JW₀]
  [CommRing U₀] [CommRing S₀]
  [Algebra K V₀] [Algebra K JW₀]
  [Algebra K U₀] [Algebra K S₀]
  [Algebra (W.map (algebraMap R K)).CoordinateRing JW₀] [Algebra (pdInfinityRing (W.map (algebraMap R K))) JW₀] [Algebra V₀ JW₀] [Algebra (pdAffineIntersection (W.map (algebraMap R K))) JW₀] [Algebra (pdInfinityRing (W.map (algebraMap R K))) V₀]
  [IsScalarTower K (W.map (algebraMap R K)).CoordinateRing JW₀] [IsScalarTower K (pdInfinityRing (W.map (algebraMap R K))) JW₀] [IsScalarTower K V₀ JW₀]
  [IsScalarTower K (pdAffineIntersection (W.map (algebraMap R K))) JW₀] [IsScalarTower K (pdInfinityRing (W.map (algebraMap R K))) V₀]
  [IsScalarTower (W.map (algebraMap R K)).CoordinateRing (pdAffineIntersection (W.map (algebraMap R K))) JW₀] [IsScalarTower (pdInfinityRing (W.map (algebraMap R K))) (pdAffineIntersection (W.map (algebraMap R K))) JW₀] [IsScalarTower (pdInfinityRing (W.map (algebraMap R K))) V₀ JW₀]
  [Algebra V₀ S₀] [Algebra (W.map (algebraMap R K)).CoordinateRing S₀] [Algebra U₀ S₀] [Algebra JW₀ S₀] [Algebra (W.map (algebraMap R K)).CoordinateRing U₀]
  [IsScalarTower K V₀ S₀] [IsScalarTower K (W.map (algebraMap R K)).CoordinateRing S₀] [IsScalarTower K U₀ S₀]
  [IsScalarTower K JW₀ S₀] [IsScalarTower K (W.map (algebraMap R K)).CoordinateRing U₀]
  [IsScalarTower V₀ JW₀ S₀] [IsScalarTower (W.map (algebraMap R K)).CoordinateRing JW₀ S₀] [IsScalarTower (W.map (algebraMap R K)).CoordinateRing U₀ S₀]

    [Algebra R U₀] [Algebra R V₀] [Algebra R S₀]
    [IsScalarTower R K U₀] [IsScalarTower R K V₀] [IsScalarTower R K S₀]
    [IsScalarTower R (W.map (algebraMap R K)).CoordinateRing U₀] [IsScalarTower R (W.map (algebraMap R K)).CoordinateRing S₀]
    [IsScalarTower R (pdInfinityRing (W.map (algebraMap R K))) V₀]
    (d : W.CoordinateRing) (b : pdInfinityRing W) (h : W.CoordinateRing)
    (d₀ : (W.map (algebraMap R K)).CoordinateRing) (b₀ : pdInfinityRing (W.map (algebraMap R K))) (h₀ : (W.map (algebraMap R K)).CoordinateRing)
    (hd : (traceCurveExtension W K).affine d = d₀)
    (hb : (traceCurveExtension W K).infinity b = b₀)
    (hh : (traceCurveExtension W K).affine h = h₀)
    [IsLocalization.Away d U] [IsLocalization.Away b V] [IsLocalization.Away h S]
    [IsLocalization.Away d₀ U₀] [IsLocalization.Away b₀ V₀] [IsLocalization.Away h₀ S₀]
    (wl : W.CoordinateRing →ₐ[R] U) (wr : pdInfinityRing W →ₐ[R] V)
    (wh : pdAffineIntersection W →ₐ[R] S)
    (wu : ∀ x, wh (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = algebraMap U S (wl x))
    (wv : ∀ x, wh (traceTransportOverlapMap W x) = algebraMap V S (wr x)) :
    ∃ (a : U →ₐ[R] U₀) (v : V →ₐ[R] V₀) (c : S →ₐ[R] S₀)
      (f : (W.map (algebraMap R K)).CoordinateRing →ₐ[K] U₀) (k : pdInfinityRing (W.map (algebraMap R K)) →ₐ[K] V₀)
      (H : pdAffineIntersection (W.map (algebraMap R K)) →ₐ[K] S₀),
      (∀ z, a (algebraMap W.CoordinateRing U z) = algebraMap (W.map (algebraMap R K)).CoordinateRing U₀ ((traceCurveExtension W K).affine z)) ∧
      (∀ z, v (algebraMap (pdInfinityRing W) V z) = algebraMap (pdInfinityRing (W.map (algebraMap R K))) V₀ ((traceCurveExtension W K).infinity z)) ∧
      (∀ z, f ((traceCurveExtension W K).affine z) = a (wl z)) ∧
      (∀ z, k ((traceCurveExtension W K).infinity z) = v (wr z)) ∧
      (∀ z, H (algebraMap (W.map (algebraMap R K)).CoordinateRing (pdAffineIntersection (W.map (algebraMap R K))) z) = algebraMap U₀ S₀ (f z)) ∧
      (∀ z, H (traceTransportOverlapMap (W.map (algebraMap R K)) z) = algebraMap V₀ S₀ (k z)) ∧
      (∀ z, H ((traceCurveExtension W K).both z) = c (wh z)) := by
  obtain ⟨a,v,c,f,k,ha,hv,hf,hk,hl,hr⟩ := transport_reference_extend_aux (JW:=JW)
    (JW₀:=JW₀) (U₀:=U₀) (V₀:=V₀) (S₀:=S₀) W d b h d₀ b₀ h₀ hd hb hh wl wr wh wu wv
  obtain ⟨H,left,right,both⟩ := transport_source_overlap (S:=K) W
    ((IsScalarTower.toAlgHom K U₀ S₀).comp f) ((IsScalarTower.toAlgHom K V₀ S₀).comp k)
    (c.comp wh) hl hr
  exact ⟨a,v,c,f,k,H,ha,hv,hf,hk,left,right,both⟩
#print axioms transport_reference_extend
end Q484.Crystal
