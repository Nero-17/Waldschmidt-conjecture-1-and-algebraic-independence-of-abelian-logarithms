import Q484.CrystalFull.TransportPowerKillSquare
import Q484.CrystalFull.TransportLiftSquareHenselCharts
namespace Q484.Crystal
universe u
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency true
variable {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
theorem transport_reference_full_sur {I : Ideal R} (g : DividedPowers I) (m : R)
    (hm : I = Ideal.span {m}) {p n : ℕ} (hp : p.Prime) (hn : (p:R)^n = 0)
    (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (sur : Function.Surjective (algebraMap R K))
    (nil : ∀ z, algebraMap R K z = 0 → IsNilpotent z)
    (ker : RingHom.ker (algebraMap R K) ≤ I)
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
    (wl : (W.map (algebraMap R K)).CoordinateRing →ₐ[K] U₀) (wr : pdInfinityRing (W.map (algebraMap R K)) →ₐ[K] V₀)
    (wh : pdAffineIntersection (W.map (algebraMap R K)) →ₐ[K] S₀)
    (wu : ∀ x, wh (algebraMap (W.map (algebraMap R K)).CoordinateRing (pdAffineIntersection (W.map (algebraMap R K))) x) = algebraMap U₀ S₀ (wl x))
    (wv : ∀ x, wh (traceTransportOverlapMap (W.map (algebraMap R K)) x) = algebraMap V₀ S₀ (wr x)) :
    ∃ (w : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
        U V S PUnit.{u+1} PUnit.{u+1} (ULift.{u} Bool))
      (a : U →ₐ[R] U₀) (v : V →ₐ[R] V₀),
      w.realized g (p^n) ∧ Function.Surjective a ∧ Function.Surjective v ∧
      RingHom.ker a.toRingHom ≤ I.map (algebraMap R U) ∧
      RingHom.ker v.toRingHom ≤ I.map (algebraMap R V) ∧
      (∀ z, a (algebraMap W.CoordinateRing U z) = algebraMap (W.map (algebraMap R K)).CoordinateRing U₀ ((traceCurveExtension W K).affine z)) ∧
      (∀ z, v (algebraMap (pdInfinityRing W) V z) = algebraMap (pdInfinityRing (W.map (algebraMap R K))) V₀ ((traceCurveExtension W K).infinity z)) ∧
      (∀ z, a (w.left.f PUnit.unit z) = wl ((traceCurveExtension W K).affine z)) ∧
      (∀ z, v (w.right.f PUnit.unit z) = wr ((traceCurveExtension W K).infinity z)) := by
  obtain ⟨a,sa,na,ha⟩ := transport_hensel_away_affine (U:=U) (V:=U₀) W sur nil d d₀ hd
  obtain ⟨v,sv,nv,hv⟩ := transport_hensel_away_infinity (U:=V) (V:=V₀) W sur nil b b₀ hb
  obtain ⟨c,_,_,hc⟩ := transport_hensel_away_affine (U:=S) (V:=S₀) W sur nil h h₀ hh
  obtain ⟨f,hf,hx,hy⟩ := transport_hensel_affine_reduced W a sa na wl
  obtain ⟨k,hk,ht,hz⟩ := transport_hensel_infinity_reduced W v sv nv wr
  obtain ⟨l,hl,lk⟩ := transport_reference_tower (V:=V) (S:=S) (J:=JW) W
  obtain ⟨r,hr,rk⟩ := transport_reference_tower (V:=V₀) (S:=S₀) (J:=JW₀) (W.map (algebraMap R K))
  have sq := transport_reference_square (K:=K) W c.toRingHom hc l r hl hr
  have au := transport_reference_natural d (traceCurveExtension W K).affine.toRingHom a.toRingHom c.toRingHom ha
    (by intro x; rw [← IsScalarTower.algebraMap_apply W.CoordinateRing U S,
      ← IsScalarTower.algebraMap_apply (W.map (algebraMap R K)).CoordinateRing U₀ S₀]; exact hc x)
  have bv := transport_reference_natural b (traceCurveExtension W K).infinity.toRingHom v.toRingHom c.toRingHom hv
    (by intro x; rw [← lk,← rk]; exact sq x)
  obtain ⟨ka,kv⟩ := transport_reference_curve_kernel W I sur ker
  have kc := transport_reference_kernel I h h₀ (traceCurveExtension W K).affine.toRingHom c.toRingHom hh hc ka
  have compat := transport_reference_overlap I W (W.map (algebraMap R K)) f k wl wr wh wu wv
    a.toRingHom v.toRingHom c.toRingHom kc au bv hx hy ht hz
  obtain ⟨w,real,left,right⟩ := transport_power_reference (S:=S) g m hm hp hn W f k compat
  refine ⟨w,a,v,real,sa,sv,transport_reference_kernel I d d₀ _ a.toRingHom hd ha ka,
    transport_reference_kernel I b b₀ _ v.toRingHom hb hv kv,ha,hv,?_,?_⟩
  · rw [left]; exact hf
  · rw [right]; exact hk
theorem transport_reference_full {I : Ideal R} (g : DividedPowers I) (m : R)
    (hm : I = Ideal.span {m}) {p n : ℕ} (hp : p.Prime) (hn : (p:R)^n = 0)
    (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (sur : Function.Surjective (algebraMap R K))
    (nil : ∀ z, algebraMap R K z = 0 → IsNilpotent z)
    (ker : RingHom.ker (algebraMap R K) ≤ I)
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
    (wl : (W.map (algebraMap R K)).CoordinateRing →ₐ[K] U₀) (wr : pdInfinityRing (W.map (algebraMap R K)) →ₐ[K] V₀)
    (wh : pdAffineIntersection (W.map (algebraMap R K)) →ₐ[K] S₀)
    (wu : ∀ x, wh (algebraMap (W.map (algebraMap R K)).CoordinateRing (pdAffineIntersection (W.map (algebraMap R K))) x) = algebraMap U₀ S₀ (wl x))
    (wv : ∀ x, wh (traceTransportOverlapMap (W.map (algebraMap R K)) x) = algebraMap V₀ S₀ (wr x)) :
    ∃ (w : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
        U V S PUnit.{u+1} PUnit.{u+1} (ULift.{u} Bool))
      (a : U →ₐ[R] U₀) (v : V →ₐ[R] V₀),
      w.realized g (p^n) ∧
      RingHom.ker a.toRingHom ≤ I.map (algebraMap R U) ∧
      RingHom.ker v.toRingHom ≤ I.map (algebraMap R V) ∧
      (∀ z, a (algebraMap W.CoordinateRing U z) = algebraMap (W.map (algebraMap R K)).CoordinateRing U₀ ((traceCurveExtension W K).affine z)) ∧
      (∀ z, v (algebraMap (pdInfinityRing W) V z) = algebraMap (pdInfinityRing (W.map (algebraMap R K))) V₀ ((traceCurveExtension W K).infinity z)) ∧
      (∀ z, a (w.left.f PUnit.unit z) = wl ((traceCurveExtension W K).affine z)) ∧
      (∀ z, v (w.right.f PUnit.unit z) = wr ((traceCurveExtension W K).infinity z)) := by
  obtain ⟨w,a,v,real,_,_,out⟩ := transport_reference_full_sur (JW:=JW) (JW₀:=JW₀)
    (U:=U) (V:=V) (S:=S) g m hm hp hn W sur nil ker d b h d₀ b₀ h₀ hd hb hh wl wr wh wu wv
  exact ⟨w,a,v,real,out⟩
#print axioms transport_reference_full
end Q484.Crystal
