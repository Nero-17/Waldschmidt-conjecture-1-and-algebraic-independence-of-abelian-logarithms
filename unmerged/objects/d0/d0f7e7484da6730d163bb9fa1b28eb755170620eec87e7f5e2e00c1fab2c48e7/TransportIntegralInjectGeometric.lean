import Q484.CrystalFull.TransportIntegralReductionLocal
import Q484.CrystalFull.TransportAvoidKernelLocalPair
namespace Q484.Crystal
universe u
open MvPolynomial
variable {k : Type u} [Field k] [DecidableEq k] [Infinite k] [IsAlgClosed k]
set_option maxHeartbeats 5000000
theorem transport_integral_geometric (E : WeierstrassCurve k) [E.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (β : AddMonoid.End E.toAffine.Point)
    (p : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField)
    (hp : tracePullEval A β p)
    {B L R J H : Type u} [CommRing B] [CommRing L] [CommRing R] [CommRing J] [CommRing H]
    [Algebra B L] [Algebra B R] [Algebra B H] (ρ : B →+* k)
(D : WeierstrassCurve.Affine B)
    [Algebra D.CoordinateRing J] [Algebra (pdInfinityRing D) J] [Algebra R J]
    [Algebra (pdAffineIntersection D) J] [Algebra (pdInfinityRing D) R]
    [IsScalarTower D.CoordinateRing (pdAffineIntersection D) J]
    [IsScalarTower (pdInfinityRing D) (pdAffineIntersection D) J] [IsScalarTower (pdInfinityRing D) R J]
    [Algebra R H] [Algebra D.CoordinateRing H] [Algebra L H] [Algebra J H] [Algebra D.CoordinateRing L]
    [IsScalarTower R J H] [IsScalarTower D.CoordinateRing J H] [IsScalarTower D.CoordinateRing L H]
    (c : D.CoordinateRing) (b : pdInfinityRing D)
    [IsLocalization.Away (algebraMap D.CoordinateRing L c) H] [IsLocalization.Away b R]
    [Algebra B J] [IsScalarTower B D.CoordinateRing J] [IsScalarTower B (pdInfinityRing D) J]
    (d : D.CoordinateRing) [IsLocalization.Away d L]
    (l : D.CoordinateRing →ₐ[B] L) (r : pdInfinityRing D →ₐ[B] R)
    (h : pdAffineIntersection D →ₐ[B] H)
    (hl : ∀ x, h (algebraMap D.CoordinateRing (pdAffineIntersection D) x) = algebraMap L H (l x))
    (hr : ∀ x, h (traceTransportOverlapMap D x) = algebraMap R H (r x))
    [IsLocalization.Away c J]
    [IsLocalization.Away (algebraMap (pdInfinityRing D) R (traceFrobZ D)) J]
    (V : WeierstrassCurve.Affine k) (f : pdAffineIntersection V →ₐ[k] E.toAffine.FunctionField)
    (q : k)
    (fx : f (algebraMap V.CoordinateRing (pdAffineIntersection V) (traceFrobX V)) = traceGenericX E.toAffine)
    (fy : f (algebraMap V.CoordinateRing (pdAffineIntersection V) (traceFrobY V)) =
      traceGenericY E.toAffine - algebraMap k E.toAffine.FunctionField q)
    (hf : Function.Injective f) (b' : pdInfinityRing V) (d' : V.CoordinateRing)
   {Y JW X S : Type u} [CommRing Y] [CommRing JW] [CommRing X] [CommRing S]
   [Algebra k Y] [Algebra k JW] [Algebra k X] [Algebra k S]
   [Algebra V.CoordinateRing JW] [Algebra (pdInfinityRing V) JW] [Algebra Y JW]
   [Algebra (pdAffineIntersection V) JW] [Algebra (pdInfinityRing V) Y]
   [IsScalarTower k (pdAffineIntersection V) JW] [IsScalarTower k (pdInfinityRing V) Y]
   [IsScalarTower V.CoordinateRing (pdAffineIntersection V) JW]
   [IsScalarTower (pdInfinityRing V) (pdAffineIntersection V) JW] [IsScalarTower (pdInfinityRing V) Y JW]
   [Algebra Y S] [Algebra V.CoordinateRing S] [Algebra X S] [Algebra JW S] [Algebra V.CoordinateRing X]
   [IsScalarTower k Y S] [IsScalarTower k V.CoordinateRing S] [IsScalarTower k X S]
   [IsScalarTower k JW S] [IsScalarTower k V.CoordinateRing X]
   [IsScalarTower Y JW S] [IsScalarTower V.CoordinateRing JW S] [IsScalarTower V.CoordinateRing X S]
   [IsLocalization.Away b' Y] [IsLocalization.Away d' X]
    (l' : V.CoordinateRing →ₐ[k] X) (r' : pdInfinityRing V →ₐ[k] Y) (w : pdAffineIntersection V →ₐ[k] S)
    (hl' : ∀ x, w (algebraMap V.CoordinateRing (pdAffineIntersection V) x) = algebraMap X S (l' x))
    (hr' : ∀ x, w (algebraMap (pdInfinityRing V) (pdAffineIntersection V) x) = algebraMap Y S (r' x))
    (G₀ : S →ₐ[k] E.toAffine.FunctionField)
    (eg₀ : ∀ x, G₀ (algebraMap V.CoordinateRing S x) = f (algebraMap V.CoordinateRing (pdAffineIntersection V) x))
    (gw : ∀ x, G₀ (w x) = p (f x))
    [IsScalarTower B D.CoordinateRing L]
    (t : B) (ht : ρ t = q)
    (act : TraceChartAction ρ
      (fun b => if b then pdLocY D L + algebraMap B L t else pdLocX D L)
      (fun b => if b then l (traceFrobY D) + algebraMap B L t else l (traceFrobX D))
      E E β)
    {κ U₁ V₁ : Type u} [Field κ] [Algebra B κ] [CommRing U₁] [CommRing V₁]
    (W : WeierstrassCurve.Affine κ) (eq : D.map (algebraMap B κ) = W)
    [Algebra W.CoordinateRing U₁] [Algebra (pdInfinityRing W) V₁]
    (D₁ : W.CoordinateRing) (B₁ : pdInfinityRing W)
    [IsLocalization.Away D₁ U₁] [IsLocalization.Away B₁ V₁]
    (hd : (traceCurveExtension D κ).affine d ≍ D₁)
    (hb : (traceCurveExtension D κ).infinity b ≍ B₁)
    (wl : W.CoordinateRing →+* U₁) (wr : pdInfinityRing W →+* V₁)
    [Algebra κ k] (tower : (algebraMap κ k).comp (algebraMap B κ) = ρ)
    (eqV : W.map (algebraMap κ k) = V)
    (hd' : (traceCurveExtension W k).affine D₁ ≍ d')
    (hb' : (traceCurveExtension W k).infinity B₁ ≍ b')
    (u : L →+* U₁) (v : R →+* V₁)
    (hu : ∀ z, u (algebraMap D.CoordinateRing L z) =
        algebraMap W.CoordinateRing U₁ (eq ▸ (traceCurveExtension D κ).affine z))
    (hv : ∀ z, v (algebraMap (pdInfinityRing D) R z) =
        algebraMap (pdInfinityRing W) V₁ (eq ▸ (traceCurveExtension D κ).infinity z))
    (hwl : ∀ a, u (l (![traceFrobX D,traceFrobY D] a)) = wl (![traceFrobX W,traceFrobY W] a))
    (hwr : ∀ a, v (r (![traceFrobT D,traceFrobZ D] a)) = wr (![traceFrobT W,traceFrobZ W] a)) :
    ∃ (i : U₁ →+* X) (j : V₁ →+* Y), Function.Injective i ∧ Function.Injective j ∧
    (∀ P : MvPolynomial (Fin 2) κ,
      i (algebraMap W.CoordinateRing U₁ (eval₂Hom (algebraMap κ W.CoordinateRing) ![traceFrobX W,traceFrobY W] P)) =
      algebraMap V.CoordinateRing X (eval₂Hom (algebraMap k V.CoordinateRing) ![traceFrobX V,traceFrobY V] (MvPolynomial.map (algebraMap κ k) P))) ∧
    (∀ a, i (wl (![traceFrobX W,traceFrobY W] a)) = l' (![traceFrobX V,traceFrobY V] a)) ∧
    (∀ P : MvPolynomial (Fin 2) κ,
      j (algebraMap (pdInfinityRing W) V₁ (eval₂Hom (algebraMap κ (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W] P)) =
      algebraMap (pdInfinityRing V) Y (eval₂Hom (algebraMap k (pdInfinityRing V)) ![traceFrobT V,traceFrobZ V] (MvPolynomial.map (algebraMap κ k) P))) ∧
    (∀ a, j (wr (![traceFrobT W,traceFrobZ W] a)) = r' (![traceFrobT V,traceFrobZ V] a)) := by
  obtain ⟨F,G,hF,hG,ef,eg,fl,gr⟩ := transport_vertical_local_pair (JW:=JW) V f hf p b' d' l' r' w hl' hr' G₀ eg₀ gw
  obtain ⟨i,j,hi,hj,basei,basej⟩ := integral_reduce_local (U₁:=U₁) (V₁:=V₁) W V eqV f hf D₁ B₁ d' b' hd' hb' F G ef eg
  subst W
  have hact := transport_vertical_chart_action E β ρ D l t q ht act
  obtain ⟨h₁,h₂⟩ := transport_vertical_integral (J:=J) E A β p hp ρ D c b d l r h hl hr V f q fx fy
    l' r' F G hF hG ef eg fl gr (i.comp u) (j.comp v)
    (by
      intro P
      rw [RingHom.comp_apply,hu]
      exact (congrArg (fun z => i (algebraMap _ U₁ z)) (transport_plane_affine_base κ D P)).trans
        (by refine (basei (MvPolynomial.map (algebraMap B κ) P)).trans ?_; rw [MvPolynomial.map_map,tower]))
    (by
      intro P
      rw [RingHom.comp_apply,hv]
      exact (congrArg (fun z => j (algebraMap _ V₁ z)) (transport_plane_infinity_base κ D P)).trans
        (by refine (basej (MvPolynomial.map (algebraMap B κ) P)).trans ?_; rw [MvPolynomial.map_map,tower])) hact
  refine ⟨i,j,hi,hj,basei,?_,basej,?_⟩
  · intro a
    rw [← hwl]
    exact h₁ a
  · intro a
    rw [← hwr]
    exact h₂ a
#print axioms transport_integral_geometric
end Q484.Crystal
