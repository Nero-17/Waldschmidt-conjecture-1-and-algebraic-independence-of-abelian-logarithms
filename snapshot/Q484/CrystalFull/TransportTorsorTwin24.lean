import Q484.CrystalFull.TransportPowerKillExtendAux
import Q484.CrystalFull.TransportSourceOverlap
import Q484.CrystalFull.TransportLiftSquareSource
namespace Q484.Crystal
universe u
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency true
variable {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
theorem transport_reference_extend_aux24 (W T : WeierstrassCurve.Affine R)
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
    (wl : T.CoordinateRing →ₐ[R] U) (wr : pdInfinityRing T →ₐ[R] V)
    (wh : pdAffineIntersection T →ₐ[R] S)
    (wu : ∀ x, wh (algebraMap T.CoordinateRing (pdAffineIntersection T) x) = algebraMap U S (wl x))
    (wv : ∀ x, wh (traceTransportOverlapMap T x) = algebraMap V S (wr x)) :
    ∃ (a : U →ₐ[R] U₀) (v : V →ₐ[R] V₀) (c : S →ₐ[R] S₀)
      (f : (T.map (algebraMap R K)).CoordinateRing →ₐ[K] U₀) (k : pdInfinityRing (T.map (algebraMap R K)) →ₐ[K] V₀),
      (∀ z, a (algebraMap W.CoordinateRing U z) = algebraMap (W.map (algebraMap R K)).CoordinateRing U₀ ((traceCurveExtension W K).affine z)) ∧
      (∀ z, v (algebraMap (pdInfinityRing W) V z) = algebraMap (pdInfinityRing (W.map (algebraMap R K))) V₀ ((traceCurveExtension W K).infinity z)) ∧
      (∀ z, f ((traceCurveExtension T K).affine z) = a (wl z)) ∧
      (∀ z, k ((traceCurveExtension T K).infinity z) = v (wr z)) ∧
      (∀ z, (c.comp wh) (algebraMap T.CoordinateRing (pdAffineIntersection T) z) =
        algebraMap U₀ S₀ (f ((traceCurveExtension T K).affine z))) ∧
      (∀ z, (c.comp wh) (traceTransportOverlapMap T z) =
        algebraMap V₀ S₀ (k ((traceCurveExtension T K).infinity z))) := by
  obtain ⟨a,ha⟩ := transport_reference_away (U:=U) (V:=U₀) (traceCurveExtension W K).affine d d₀ hd
  obtain ⟨v,hv⟩ := transport_reference_away (U:=V) (V:=V₀) (traceCurveExtension W K).infinity b b₀ hb
  obtain ⟨c,hc⟩ := transport_reference_away (U:=S) (V:=S₀) (traceCurveExtension W K).affine h h₀ hh
  obtain ⟨f,hf⟩ := transport_source_affine (S:=K) T wl a
  obtain ⟨k,hk⟩ := transport_source_infinity (S:=K) T wr v
  obtain ⟨l,hl,lk⟩ := transport_reference_tower (V:=V) (S:=S) (J:=JW) W
  obtain ⟨r,hr,rk⟩ := transport_reference_tower (V:=V₀) (S:=S₀) (J:=JW₀) (W.map (algebraMap R K))
  have sq := transport_reference_square (K:=K) W c.toRingHom hc l r hl hr
  have au := transport_reference_natural d (traceCurveExtension W K).affine.toRingHom a.toRingHom c.toRingHom ha
    (by intro x; rw [← IsScalarTower.algebraMap_apply W.CoordinateRing U S,
      ← IsScalarTower.algebraMap_apply (W.map (algebraMap R K)).CoordinateRing U₀ S₀]; exact hc x)
  have bv := transport_reference_natural b (traceCurveExtension W K).infinity.toRingHom v.toRingHom c.toRingHom hv
    (by intro x; rw [← lk,← rk]; exact sq x)
  refine ⟨a,v,c,f,k,ha,hv,hf,hk,?_,?_⟩
  · intro z
    rw [AlgHom.comp_apply,wu,hf]
    exact au _
  · intro z
    rw [AlgHom.comp_apply,wv,hk]
    exact bv _
#print axioms transport_reference_extend_aux24
theorem transport_reference_extend24 (W T : WeierstrassCurve.Affine R)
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
    (wl : T.CoordinateRing →ₐ[R] U) (wr : pdInfinityRing T →ₐ[R] V)
    (wh : pdAffineIntersection T →ₐ[R] S)
    (wu : ∀ x, wh (algebraMap T.CoordinateRing (pdAffineIntersection T) x) = algebraMap U S (wl x))
    (wv : ∀ x, wh (traceTransportOverlapMap T x) = algebraMap V S (wr x)) :
    ∃ (a : U →ₐ[R] U₀) (v : V →ₐ[R] V₀) (c : S →ₐ[R] S₀)
      (f : (T.map (algebraMap R K)).CoordinateRing →ₐ[K] U₀) (k : pdInfinityRing (T.map (algebraMap R K)) →ₐ[K] V₀)
      (H : pdAffineIntersection (T.map (algebraMap R K)) →ₐ[K] S₀),
      (∀ z, a (algebraMap W.CoordinateRing U z) = algebraMap (W.map (algebraMap R K)).CoordinateRing U₀ ((traceCurveExtension W K).affine z)) ∧
      (∀ z, v (algebraMap (pdInfinityRing W) V z) = algebraMap (pdInfinityRing (W.map (algebraMap R K))) V₀ ((traceCurveExtension W K).infinity z)) ∧
      (∀ z, f ((traceCurveExtension T K).affine z) = a (wl z)) ∧
      (∀ z, k ((traceCurveExtension T K).infinity z) = v (wr z)) ∧
      (∀ z, H (algebraMap (T.map (algebraMap R K)).CoordinateRing (pdAffineIntersection (T.map (algebraMap R K))) z) = algebraMap U₀ S₀ (f z)) ∧
      (∀ z, H (traceTransportOverlapMap (T.map (algebraMap R K)) z) = algebraMap V₀ S₀ (k z)) ∧
      (∀ z, H ((traceCurveExtension T K).both z) = c (wh z)) := by
  obtain ⟨a,v,c,f,k,ha,hv,hf,hk,hl,hr⟩ := transport_reference_extend_aux24 (JW:=JW)
    (JW₀:=JW₀) (U₀:=U₀) (V₀:=V₀) (S₀:=S₀) W T d b h d₀ b₀ h₀ hd hb hh wl wr wh wu wv
  obtain ⟨H,left,right,both⟩ := transport_source_overlap (S:=K) T
    ((IsScalarTower.toAlgHom K U₀ S₀).comp f) ((IsScalarTower.toAlgHom K V₀ S₀).comp k)
    (c.comp wh) hl hr
  exact ⟨a,v,c,f,k,H,ha,hv,hf,hk,left,right,both⟩
#print axioms transport_reference_extend24

theorem transport_reference_extend_eq24 (W T : WeierstrassCurve.Affine R) (D L : WeierstrassCurve.Affine K) (eq : (W.map (algebraMap R K)) = D) (eqT : T.map (algebraMap R K) = L)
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
  [Algebra D.CoordinateRing JW₀] [Algebra (pdInfinityRing D) JW₀] [Algebra V₀ JW₀] [Algebra (pdAffineIntersection D) JW₀] [Algebra (pdInfinityRing D) V₀]
  [IsScalarTower K D.CoordinateRing JW₀] [IsScalarTower K (pdInfinityRing D) JW₀] [IsScalarTower K V₀ JW₀]
  [IsScalarTower K (pdAffineIntersection D) JW₀] [IsScalarTower K (pdInfinityRing D) V₀]
  [IsScalarTower D.CoordinateRing (pdAffineIntersection D) JW₀] [IsScalarTower (pdInfinityRing D) (pdAffineIntersection D) JW₀] [IsScalarTower (pdInfinityRing D) V₀ JW₀]
  [Algebra V₀ S₀] [Algebra D.CoordinateRing S₀] [Algebra U₀ S₀] [Algebra JW₀ S₀] [Algebra D.CoordinateRing U₀]
  [IsScalarTower K V₀ S₀] [IsScalarTower K D.CoordinateRing S₀] [IsScalarTower K U₀ S₀]
  [IsScalarTower K JW₀ S₀] [IsScalarTower K D.CoordinateRing U₀]
  [IsScalarTower V₀ JW₀ S₀] [IsScalarTower D.CoordinateRing JW₀ S₀] [IsScalarTower D.CoordinateRing U₀ S₀]

    [Algebra R U₀] [Algebra R V₀] [Algebra R S₀]
    [IsScalarTower R K U₀] [IsScalarTower R K V₀] [IsScalarTower R K S₀]
    [IsScalarTower R D.CoordinateRing U₀] [IsScalarTower R D.CoordinateRing S₀]
    [IsScalarTower R (pdInfinityRing D) V₀]
    (d : W.CoordinateRing) (b : pdInfinityRing W) (h : W.CoordinateRing)
    (d₀ : D.CoordinateRing) (b₀ : pdInfinityRing D) (h₀ : D.CoordinateRing)
    (hd : (traceCurveExtension W K).affine d ≍ d₀)
    (hb : (traceCurveExtension W K).infinity b ≍ b₀)
    (hh : (traceCurveExtension W K).affine h ≍ h₀)
    [IsLocalization.Away d U] [IsLocalization.Away b V] [IsLocalization.Away h S]
    [IsLocalization.Away d₀ U₀] [IsLocalization.Away b₀ V₀] [IsLocalization.Away h₀ S₀]
    (wl : T.CoordinateRing →ₐ[R] U) (wr : pdInfinityRing T →ₐ[R] V)
    (wh : pdAffineIntersection T →ₐ[R] S)
    (wu : ∀ x, wh (algebraMap T.CoordinateRing (pdAffineIntersection T) x) = algebraMap U S (wl x))
    (wv : ∀ x, wh (traceTransportOverlapMap T x) = algebraMap V S (wr x)) :
    ∃ (a : U →ₐ[R] U₀) (v : V →ₐ[R] V₀) (c : S →ₐ[R] S₀)
      (f : L.CoordinateRing →ₐ[K] U₀) (k : pdInfinityRing L →ₐ[K] V₀)
      (H : pdAffineIntersection L →ₐ[K] S₀),

      (∀ z, H (algebraMap L.CoordinateRing (pdAffineIntersection L) z) = algebraMap U₀ S₀ (f z)) ∧
      (∀ z, H (traceTransportOverlapMap L z) = algebraMap V₀ S₀ (k z)) ∧
      (∀ i, a (algebraMap W.CoordinateRing U (![traceFrobX W,traceFrobY W] i)) = algebraMap D.CoordinateRing U₀ (![traceFrobX D,traceFrobY D] i)) ∧
      (∀ i, a (wl (![traceFrobX T,traceFrobY T] i)) = f (![traceFrobX L,traceFrobY L] i)) ∧
      (∀ i, v (algebraMap (pdInfinityRing W) V (![traceFrobT W,traceFrobZ W] i)) = algebraMap (pdInfinityRing D) V₀ (![traceFrobT D,traceFrobZ D] i)) ∧
      (∀ i, v (wr (![traceFrobT T,traceFrobZ T] i)) = k (![traceFrobT L,traceFrobZ L] i)) := by
  subst L
  subst D
  obtain ⟨a,v,c,f,k,H,ha,hv,hf,hk,left,right,_⟩ := transport_reference_extend24 (JW:=JW)
    (JW₀:=JW₀) (U₀:=U₀) (V₀:=V₀) (S₀:=S₀) W T d b h d₀ b₀ h₀
      (eq_of_heq hd) (eq_of_heq hb) (eq_of_heq hh) wl wr wh wu wv
  refine ⟨a,v,c,f,k,H,left,right,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp [ha,(traceCurveExtension W K).x,(traceCurveExtension W K).y]
  · intro i
    fin_cases i <;> simp [← hf,(traceCurveExtension T K).x,(traceCurveExtension T K).y]
  · intro i
    fin_cases i <;> simp [hv,(traceCurveExtension W K).t,(traceCurveExtension W K).z]
  · intro i
    fin_cases i <;> simp [← hk,(traceCurveExtension T K).t,(traceCurveExtension T K).z]
#print axioms transport_reference_extend_eq24
end Q484.Crystal
