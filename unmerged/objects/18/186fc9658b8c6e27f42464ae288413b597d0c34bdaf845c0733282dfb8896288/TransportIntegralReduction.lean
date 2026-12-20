import Q484.CrystalFull.TransportAvoidKernelIntegral
import Q484.CrystalFull.TransportAvoidKernelChartAction
import Q484.CrystalFull.TransportReferenceFromReduction
namespace Q484.Crystal
universe u
theorem integral_reduction_map {A C U V : Type u} [CommRing A] [CommRing C] [CommRing U] [CommRing V]
    [Algebra A U] [Algebra C V] (f : A →+* C) (d : A) (e : C) (he : f d = e)
    [IsLocalization.Away d U] [IsLocalization.Away e V] :
    ∃ a : U →+* V, ∀ x, a (algebraMap A U x) = algebraMap C V (f x) := by
  have h : IsUnit (((algebraMap C V).comp f) d) := by
    rw [RingHom.comp_apply,he]
    exact IsLocalization.Away.algebraMap_isUnit e
  exact ⟨IsLocalization.Away.lift d h, fun x => IsLocalization.Away.lift_eq d h x⟩
open MvPolynomial
variable {k : Type u} [Field k] [DecidableEq k] [Infinite k] [IsAlgClosed k]
set_option maxHeartbeats 5000000
theorem transport_integral_reduction (E : WeierstrassCurve k) [E.IsElliptic]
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
    {X Y : Type u} [CommRing X] [CommRing Y] [Algebra k X] [Algebra k Y]
    [Algebra V.CoordinateRing X] [Algebra (pdInfinityRing V) Y]
    (l' : V.CoordinateRing →ₐ[k] X) (r' : pdInfinityRing V →ₐ[k] Y)
    (F : X →ₐ[k] E.toAffine.FunctionField) (G : Y →ₐ[k] E.toAffine.FunctionField)
    (hF : Function.Injective F) (hG : Function.Injective G)
    (ef : ∀ x, F (algebraMap V.CoordinateRing X x) = f (algebraMap V.CoordinateRing (pdAffineIntersection V) x))
    (eg : ∀ x, G (algebraMap (pdInfinityRing V) Y x) = f (algebraMap (pdInfinityRing V) (pdAffineIntersection V) x))
    (fl : ∀ x, F (l' x) = p (f (algebraMap V.CoordinateRing (pdAffineIntersection V) x)))
    (gr : ∀ x, G (r' x) = p (f (algebraMap (pdInfinityRing V) (pdAffineIntersection V) x)))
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
    (i : U₁ →+* X) (j : V₁ →+* Y) (hi : Function.Injective i) (hj : Function.Injective j)
    (σ : κ →+* k) (tower : σ.comp (algebraMap B κ) = ρ)
    (basei : ∀ P : MvPolynomial (Fin 2) κ,
      i (algebraMap W.CoordinateRing U₁ (eval₂Hom (algebraMap κ W.CoordinateRing) ![traceFrobX W,traceFrobY W] P)) =
      algebraMap V.CoordinateRing X (eval₂Hom (algebraMap k V.CoordinateRing) ![traceFrobX V,traceFrobY V] (MvPolynomial.map σ P)))
    (vali : ∀ a, i (wl (![traceFrobX W,traceFrobY W] a)) = l' (![traceFrobX V,traceFrobY V] a))
    (basej : ∀ P : MvPolynomial (Fin 2) κ,
      j (algebraMap (pdInfinityRing W) V₁ (eval₂Hom (algebraMap κ (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W] P)) =
      algebraMap (pdInfinityRing V) Y (eval₂Hom (algebraMap k (pdInfinityRing V)) ![traceFrobT V,traceFrobZ V] (MvPolynomial.map σ P)))
    (valj : ∀ a, j (wr (![traceFrobT W,traceFrobZ W] a)) = r' (![traceFrobT V,traceFrobZ V] a)) :
    ∃ (u : L →+* U₁) (v : R →+* V₁),
      (∀ z, u (algebraMap D.CoordinateRing L z) =
        algebraMap W.CoordinateRing U₁ (eq ▸ (traceCurveExtension D κ).affine z)) ∧
      (∀ z, v (algebraMap (pdInfinityRing D) R z) =
        algebraMap (pdInfinityRing W) V₁ (eq ▸ (traceCurveExtension D κ).infinity z)) ∧
      (∀ a, u (l (![traceFrobX D,traceFrobY D] a)) = wl (![traceFrobX W,traceFrobY W] a)) ∧
      ∀ a, v (r (![traceFrobT D,traceFrobZ D] a)) = wr (![traceFrobT W,traceFrobZ W] a) := by
  subst W
  obtain ⟨u,hu⟩ := integral_reduction_map (U:=L) (V:=U₁) (traceCurveExtension D κ).affine.toRingHom d D₁ (eq_of_heq hd)
  obtain ⟨v,hv⟩ := integral_reduction_map (U:=R) (V:=V₁) (traceCurveExtension D κ).infinity.toRingHom b B₁ (eq_of_heq hb)
  refine ⟨u,v,hu,hv,?_⟩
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
  exact ⟨fun a => hi ((h₁ a).trans (vali a).symm),fun a => hj ((h₂ a).trans (valj a).symm)⟩
#print axioms transport_integral_reduction
end Q484.Crystal
