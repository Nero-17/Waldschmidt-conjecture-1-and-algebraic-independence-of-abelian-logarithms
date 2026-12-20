import Q484.CrystalFull.TransportIntegralReductionDirect
namespace Q484.Crystal
universe u
open MvPolynomial
variable {k : Type u} [Field k] [DecidableEq k] [Infinite k] [IsAlgClosed k]
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 10000
theorem transport_integral_field_second (E : WeierstrassCurve k) [E.IsElliptic]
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
    (hf : Function.Injective f)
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
    (nd : D₁ ≠ 0) (nb : B₁ ≠ 0)
    (u : L →+* U₁) (v : R →+* V₁)
    (hu : ∀ z, u (algebraMap D.CoordinateRing L z) =
        algebraMap W.CoordinateRing U₁ (eq ▸ (traceCurveExtension D κ).affine z))
    (hv : ∀ z, v (algebraMap (pdInfinityRing D) R z) =
        algebraMap (pdInfinityRing W) V₁ (eq ▸ (traceCurveExtension D κ).infinity z))
    (hwl : ∀ a, u (l (![traceFrobX D,traceFrobY D] a)) = wl (![traceFrobX W,traceFrobY W] a))
    (hwr : ∀ a, v (r (![traceFrobT D,traceFrobZ D] a)) = wr (![traceFrobT W,traceFrobZ W] a)) 
    {B₂ L₂ R₂ J₂ H₂ : Type u} [CommRing B₂] [CommRing L₂] [CommRing R₂] [CommRing J₂] [CommRing H₂]
    [Algebra B₂ L₂] [Algebra B₂ R₂] [Algebra B₂ H₂] (ρ₂ : B₂ →+* k)
(D₂ : WeierstrassCurve.Affine B₂)
    [Algebra D₂.CoordinateRing J₂] [Algebra (pdInfinityRing D₂) J₂] [Algebra R₂ J₂]
    [Algebra (pdAffineIntersection D₂) J₂] [Algebra (pdInfinityRing D₂) R₂]
    [IsScalarTower D₂.CoordinateRing (pdAffineIntersection D₂) J₂]
    [IsScalarTower (pdInfinityRing D₂) (pdAffineIntersection D₂) J₂] [IsScalarTower (pdInfinityRing D₂) R₂ J₂]
    [Algebra R₂ H₂] [Algebra D₂.CoordinateRing H₂] [Algebra L₂ H₂] [Algebra J₂ H₂] [Algebra D₂.CoordinateRing L₂]
    [IsScalarTower R₂ J₂ H₂] [IsScalarTower D₂.CoordinateRing J₂ H₂] [IsScalarTower D₂.CoordinateRing L₂ H₂]
    (c₂ : D₂.CoordinateRing) (b₂ : pdInfinityRing D₂)
    [IsLocalization.Away (algebraMap D₂.CoordinateRing L₂ c₂) H₂] [IsLocalization.Away b₂ R₂]
    [Algebra B₂ J₂] [IsScalarTower B₂ D₂.CoordinateRing J₂] [IsScalarTower B₂ (pdInfinityRing D₂) J₂]
    (d₂ : D₂.CoordinateRing) [IsLocalization.Away d₂ L₂]
    (l₂ : D₂.CoordinateRing →ₐ[B₂] L₂) (r₂ : pdInfinityRing D₂ →ₐ[B₂] R₂)
    (h₂ : pdAffineIntersection D₂ →ₐ[B₂] H₂)
    (hl₂ : ∀ x, h₂ (algebraMap D₂.CoordinateRing (pdAffineIntersection D₂) x) = algebraMap L₂ H₂ (l₂ x))
    (hr₂ : ∀ x, h₂ (traceTransportOverlapMap D₂ x) = algebraMap R₂ H₂ (r₂ x))
    [IsLocalization.Away c₂ J₂]
    [IsLocalization.Away (algebraMap (pdInfinityRing D₂) R₂ (traceFrobZ D₂)) J₂]
    [IsScalarTower B₂ D₂.CoordinateRing L₂]
    (t₂ : B₂) (ht₂ : ρ₂ t₂ = q)
    (act₂ : TraceChartAction ρ₂
      (fun b₂ => if b₂ then pdLocY D₂ L₂ + algebraMap B₂ L₂ t₂ else pdLocX D₂ L₂)
      (fun b₂ => if b₂ then l₂ (traceFrobY D₂) + algebraMap B₂ L₂ t₂ else l₂ (traceFrobX D₂))
      E E β)
    [Algebra B₂ κ] (eq₂ : D₂.map (algebraMap B₂ κ) = W)
    (hd₂ : (traceCurveExtension D₂ κ).affine d₂ ≍ D₁)
    (hb₂ : (traceCurveExtension D₂ κ).infinity b₂ ≍ B₁)
    (tower₂ : (algebraMap κ k).comp (algebraMap B₂ κ) = ρ₂) :
    ∃ (u₂ : L₂ →+* U₁) (v₂ : R₂ →+* V₁),
      (∀ z, u₂ (algebraMap D₂.CoordinateRing L₂ z) =
        algebraMap W.CoordinateRing U₁ (eq₂ ▸ (traceCurveExtension D₂ κ).affine z)) ∧
      (∀ z, v₂ (algebraMap (pdInfinityRing D₂) R₂ z) =
        algebraMap (pdInfinityRing W) V₁ (eq₂ ▸ (traceCurveExtension D₂ κ).infinity z)) ∧
      (∀ a, u₂ (l₂ (![traceFrobX D₂,traceFrobY D₂] a)) = wl (![traceFrobX W,traceFrobY W] a)) ∧
      ∀ a, v₂ (r₂ (![traceFrobT D₂,traceFrobZ D₂] a)) = wr (![traceFrobT W,traceFrobZ W] a) := by
  obtain ⟨i,j,hi,hj,basei,basej⟩ := transport_geo_embed (U₁:=U₁) (V₁:=V₁) W V eqV f hf D₁ B₁ nd nb
  let l' (x) := p (f (algebraMap V.CoordinateRing (pdAffineIntersection V) x))
  let r' (x) := p (f (algebraMap (pdInfinityRing V) (pdAffineIntersection V) x))
  have val :
      (∀ a, i (wl (![traceFrobX W,traceFrobY W] a)) = l' (![traceFrobX V,traceFrobY V] a)) ∧
      (∀ a, j (wr (![traceFrobT W,traceFrobZ W] a)) = r' (![traceFrobT V,traceFrobZ V] a)) := by
    cases eq
    have hact := transport_vertical_chart_action E β ρ D l t q ht act
    obtain ⟨h₁,h₂⟩ := transport_geo_direct (J:=J) E A β p hp ρ D c b d l r h hl hr V f q fx fy
      (i.comp u) (j.comp v)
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
    refine ⟨fun a => ?_,fun a => ?_⟩
    · rw [← hwl]
      exact h₁ a
    · rw [← hwr]
      exact h₂ a
  cases eq₂
  obtain ⟨u₂,hu₂⟩ := integral_reduction_map (U:=L₂) (V:=U₁) (traceCurveExtension D₂ κ).affine.toRingHom d₂ D₁ (eq_of_heq hd₂)
  obtain ⟨v₂,hv₂⟩ := integral_reduction_map (U:=R₂) (V:=V₁) (traceCurveExtension D₂ κ).infinity.toRingHom b₂ B₁ (eq_of_heq hb₂)
  have hact := transport_vertical_chart_action E β ρ₂ D₂ l₂ t₂ q ht₂ act₂
  obtain ⟨h₁,h₂'⟩ := transport_geo_direct (J:=J₂) E A β p hp ρ₂ D₂ c₂ b₂ d₂ l₂ r₂ h₂ hl₂ hr₂ V f q fx fy
    (i.comp u₂) (j.comp v₂)
    (by
      intro P
      rw [RingHom.comp_apply,hu₂]
      exact (congrArg (fun z => i (algebraMap _ U₁ z)) (transport_plane_affine_base κ D₂ P)).trans
        (by refine (basei (MvPolynomial.map (algebraMap B₂ κ) P)).trans ?_; rw [MvPolynomial.map_map,tower₂]))
    (by
      intro P
      rw [RingHom.comp_apply,hv₂]
      exact (congrArg (fun z => j (algebraMap _ V₁ z)) (transport_plane_infinity_base κ D₂ P)).trans
        (by refine (basej (MvPolynomial.map (algebraMap B₂ κ) P)).trans ?_; rw [MvPolynomial.map_map,tower₂])) hact
  exact ⟨u₂,v₂,hu₂,hv₂,fun a => hi ((h₁ a).trans (val.1 a).symm),fun a => hj ((h₂' a).trans (val.2 a).symm)⟩
#print axioms transport_integral_field_second
end Q484.Crystal
