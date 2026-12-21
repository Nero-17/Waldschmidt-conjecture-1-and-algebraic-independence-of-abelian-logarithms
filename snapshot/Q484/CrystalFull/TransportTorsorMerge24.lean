import Q484.CrystalFull.TransportTorsorFullSur24
import Q484.CrystalFull.TransportTorsorTwin24
import Q484.CrystalFull.TransportLiftSquareHenselCharts
namespace Q484.Crystal
universe u
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency true
variable {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
theorem transport_reference_merge24 {I : Ideal R} (g : DividedPowers I) (m : R)
    (hm : I = Ideal.span {m}) {p n : ℕ} (hp : p.Prime) (hn : (p:R)^n = 0)
    (W : WeierstrassCurve.Affine R) [W.IsElliptic] (T : WeierstrassCurve.Affine R) [T.IsElliptic]
    {k : Type u} [CommRing k] [Algebra k K] (E F : WeierstrassCurve.Affine k)
    (eq : E.map (algebraMap k K) = (W.map (algebraMap R K)))
    (eqT : F.map (algebraMap k K) = T.map (algebraMap R K))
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
   {V₁ JW₁ U₁ S₁ : Type u} [CommRing V₁] [CommRing JW₁]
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

    [Algebra R U₀] [Algebra R V₀] [Algebra R S₀]
    [IsScalarTower R K U₀] [IsScalarTower R K V₀] [IsScalarTower R K S₀]
    [IsScalarTower R (W.map (algebraMap R K)).CoordinateRing U₀] [IsScalarTower R (W.map (algebraMap R K)).CoordinateRing S₀]
    [IsScalarTower R (pdInfinityRing (W.map (algebraMap R K))) V₀]
    [Algebra k U₀] [Algebra k V₀] [Algebra k S₀]
    [IsScalarTower k K U₀] [IsScalarTower k K V₀] [IsScalarTower k K S₀]
    [IsScalarTower k (W.map (algebraMap R K)).CoordinateRing U₀] [IsScalarTower k (W.map (algebraMap R K)).CoordinateRing S₀]
    [IsScalarTower k (pdInfinityRing (W.map (algebraMap R K))) V₀]
    (d : W.CoordinateRing) (b : pdInfinityRing W) (h : W.CoordinateRing)
    (d₁ : E.CoordinateRing) (b₁ : pdInfinityRing E) (h₁ : E.CoordinateRing)
    (hd : (traceCurveExtension E K).affine d₁ ≍ (traceCurveExtension W K).affine d)
    (hb : (traceCurveExtension E K).infinity b₁ ≍ (traceCurveExtension W K).infinity b)
    (hh : (traceCurveExtension E K).affine h₁ ≍ (traceCurveExtension W K).affine h)
    [IsLocalization.Away d U] [IsLocalization.Away b V] [IsLocalization.Away h S]
    [IsLocalization.Away d₁ U₁] [IsLocalization.Away b₁ V₁] [IsLocalization.Away h₁ S₁]
    [IsLocalization.Away ((traceCurveExtension W K).affine d) U₀]
    [IsLocalization.Away ((traceCurveExtension W K).infinity b) V₀]
    [IsLocalization.Away ((traceCurveExtension W K).affine h) S₀]
    (wl : F.CoordinateRing →ₐ[k] U₁) (wr : pdInfinityRing F →ₐ[k] V₁)
    (wh : pdAffineIntersection F →ₐ[k] S₁)
    (wu : ∀ x, wh (algebraMap F.CoordinateRing (pdAffineIntersection F) x) = algebraMap U₁ S₁ (wl x))
    (wv : ∀ x, wh (traceTransportOverlapMap F x) = algebraMap V₁ S₁ (wr x)) :
    ∃ (w : PrimitiveCover R T.CoordinateRing (pdInfinityRing T) (pdAffineIntersection T)
        U V S PUnit.{u+1} PUnit.{u+1} (ULift.{u} Bool))
      (a : U →ₐ[R] U₀) (v : V →ₐ[R] V₀) (gu : U₁ →ₐ[k] U₀) (gv : V₁ →ₐ[k] V₀),
      w.realized g (p^n) ∧
      Function.Surjective a ∧ RingHom.ker a.toRingHom ≤ I.map (algebraMap R U) ∧
      (∀ z r, algebraMap k K z = algebraMap R K r →
        gu (algebraMap E.CoordinateRing U₁ (algebraMap k E.CoordinateRing z)) = a (algebraMap R U r)) ∧
      (∀ i, gu (algebraMap E.CoordinateRing U₁ (![traceFrobX E,traceFrobY E] i)) =
        a (algebraMap W.CoordinateRing U (![traceFrobX W,traceFrobY W] i))) ∧
      (∀ i, gu (wl (![traceFrobX F,traceFrobY F] i)) =
        a (w.left.f PUnit.unit (![traceFrobX T,traceFrobY T] i))) ∧
      Function.Surjective v ∧ RingHom.ker v.toRingHom ≤ I.map (algebraMap R V) ∧
      (∀ z r, algebraMap k K z = algebraMap R K r →
        gv (algebraMap (pdInfinityRing E) V₁ (algebraMap k (pdInfinityRing E) z)) = v (algebraMap R V r)) ∧
      (∀ i, gv (algebraMap (pdInfinityRing E) V₁ (![traceFrobT E,traceFrobZ E] i)) =
        v (algebraMap (pdInfinityRing W) V (![traceFrobT W,traceFrobZ W] i))) ∧
      (∀ i, gv (wr (![traceFrobT F,traceFrobZ F] i)) =
        v (w.right.f PUnit.unit (![traceFrobT T,traceFrobZ T] i))) := by
  obtain ⟨gu,gv,_,f,t,H,left,right,xu,yu,xv,yv⟩ := transport_reference_extend_eq24
    (JW:=JW₁) (JW₀:=JW₀) (U₀:=U₀) (V₀:=V₀) (S₀:=S₀) E F (W.map (algebraMap R K)) (T.map (algebraMap R K)) eq eqT d₁ b₁ h₁
    _ _ _ hd hb hh wl wr wh wu wv
  obtain ⟨w,a,v,real,sa,sv,ka,kv,ha,hv,hf,hk⟩ := transport_reference_full_sur24
    (JW:=JW) (JW₀:=JW₀) (U:=U) (V:=V) (S:=S) g m hm hp hn W T sur nil ker
    d b h _ _ _ rfl rfl rfl f t H left right
  refine ⟨w,a,v,gu,gv,real,sa,ka,?_,?_,?_,sv,kv,?_,?_,?_⟩
  · intro z r e
    rw [← IsScalarTower.algebraMap_apply k E.CoordinateRing U₁,AlgHom.commutes,AlgHom.commutes,
      IsScalarTower.algebraMap_apply k K U₀,IsScalarTower.algebraMap_apply R K U₀,e]
  · intro i
    rw [xu,ha]
    fin_cases i <;> simp [(traceCurveExtension W K).x,(traceCurveExtension W K).y]
  · intro i
    rw [yu,hf]
    fin_cases i <;> simp [(traceCurveExtension T K).x,(traceCurveExtension T K).y]
  · intro z r e
    rw [← IsScalarTower.algebraMap_apply k (pdInfinityRing E) V₁,AlgHom.commutes,AlgHom.commutes,
      IsScalarTower.algebraMap_apply k K V₀,IsScalarTower.algebraMap_apply R K V₀,e]
  · intro i
    rw [xv,hv]
    fin_cases i <;> simp [(traceCurveExtension W K).t,(traceCurveExtension W K).z]
  · intro i
    rw [yv,hk]
    fin_cases i <;> simp [(traceCurveExtension T K).t,(traceCurveExtension T K).z]
#print axioms transport_reference_merge24
end Q484.Crystal
