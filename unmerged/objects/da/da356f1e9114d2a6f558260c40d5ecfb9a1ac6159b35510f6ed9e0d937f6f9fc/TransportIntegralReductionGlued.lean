import Q484.CrystalFull.TransportIntegralReductionTri
namespace Q484.Crystal
universe u
set_option maxHeartbeats 3600000
theorem integral_reduce_glued {B k  : Type u} [CommRing B] [Field k] [Algebra B k]

    (sur : Function.Surjective (algebraMap B k)) (D : WeierstrassCurve.Affine B)
    (E : WeierstrassCurve.Affine k) (eq : D.map (algebraMap B k) = E)
   {V J U H : Type u} [CommRing V] [CommRing J]
  [CommRing U] [CommRing H]
  [Algebra B V] [Algebra B J]
  [Algebra B U] [Algebra B H]
  [Algebra D.CoordinateRing J] [Algebra (pdInfinityRing D) J] [Algebra V J] [Algebra (pdAffineIntersection D) J] [Algebra (pdInfinityRing D) V]
  [IsScalarTower B D.CoordinateRing J] [IsScalarTower B (pdInfinityRing D) J] [IsScalarTower B V J]
  [IsScalarTower B (pdAffineIntersection D) J] [IsScalarTower B (pdInfinityRing D) V]
  [IsScalarTower D.CoordinateRing (pdAffineIntersection D) J] [IsScalarTower (pdInfinityRing D) (pdAffineIntersection D) J] [IsScalarTower (pdInfinityRing D) V J]
  [Algebra V H] [Algebra D.CoordinateRing H] [Algebra U H] [Algebra J H] [Algebra D.CoordinateRing U]
  [IsScalarTower B V H] [IsScalarTower B D.CoordinateRing H] [IsScalarTower B U H]
  [IsScalarTower B J H] [IsScalarTower B D.CoordinateRing U]
  [IsScalarTower V J H] [IsScalarTower D.CoordinateRing J H] [IsScalarTower D.CoordinateRing U H]
   {Y M X S : Type u} [CommRing Y] [CommRing M]
  [CommRing X] [CommRing S]
  [Algebra k Y] [Algebra k M]
  [Algebra k X] [Algebra k S]
  [Algebra E.CoordinateRing M] [Algebra (pdInfinityRing E) M] [Algebra Y M] [Algebra (pdAffineIntersection E) M] [Algebra (pdInfinityRing E) Y]
  [IsScalarTower k E.CoordinateRing M] [IsScalarTower k (pdInfinityRing E) M] [IsScalarTower k Y M]
  [IsScalarTower k (pdAffineIntersection E) M] [IsScalarTower k (pdInfinityRing E) Y]
  [IsScalarTower E.CoordinateRing (pdAffineIntersection E) M] [IsScalarTower (pdInfinityRing E) (pdAffineIntersection E) M] [IsScalarTower (pdInfinityRing E) Y M]
  [Algebra Y S] [Algebra E.CoordinateRing S] [Algebra X S] [Algebra M S] [Algebra E.CoordinateRing X]
  [IsScalarTower k Y S] [IsScalarTower k E.CoordinateRing S] [IsScalarTower k X S]
  [IsScalarTower k M S] [IsScalarTower k E.CoordinateRing X]
  [IsScalarTower Y M S] [IsScalarTower E.CoordinateRing M S] [IsScalarTower E.CoordinateRing X S]
    (d : D.CoordinateRing) (b : pdInfinityRing D) (d' : E.CoordinateRing) (b' : pdInfinityRing E)
    [IsLocalization.Away d U] [IsLocalization.Away b V] [IsLocalization.Away d' X] [IsLocalization.Away b' Y]
    (hd : (traceCurveExtension D k).affine d ≍ d') (hb : (traceCurveExtension D k).infinity b ≍ b')
    (l : D.CoordinateRing →ₐ[B] U) (r : pdInfinityRing D →ₐ[B] V)
    (h : pdAffineIntersection D →ₐ[B] H)
    (hl : ∀ x, h (algebraMap D.CoordinateRing (pdAffineIntersection D) x) = algebraMap U H (l x))
    (hr : ∀ x, h (traceTransportOverlapMap D x) = algebraMap V H (r x))
    (c : D.CoordinateRing) (c' : E.CoordinateRing) (hc : (traceCurveExtension D k).affine c ≍ c')
    [IsLocalization.Away (c*d) H] [IsLocalization.Away (c'*d') S] :
    ∃ (wl : E.CoordinateRing →ₐ[k] X) (wr : pdInfinityRing E →ₐ[k] Y) (wh : pdAffineIntersection E →ₐ[k] S) (u : U →+* X) (v : V →+* Y),
      (∀ x, wh (algebraMap E.CoordinateRing (pdAffineIntersection E) x) = algebraMap X S (wl x)) ∧
      (∀ x, wh (traceTransportOverlapMap E x) = algebraMap Y S (wr x)) ∧
      (∀ z, u (algebraMap D.CoordinateRing U z) =
        algebraMap E.CoordinateRing X (eq ▸ (traceCurveExtension D k).affine z)) ∧
      (∀ z, v (algebraMap (pdInfinityRing D) V z) =
        algebraMap (pdInfinityRing E) Y (eq ▸ (traceCurveExtension D k).infinity z)) ∧
      (∀ a, u (l (![traceFrobX D,traceFrobY D] a)) = wl (![traceFrobX E,traceFrobY E] a)) ∧
      ∀ a, v (r (![traceFrobT D,traceFrobZ D] a)) = wr (![traceFrobT E,traceFrobZ E] a) := by
  subst E
  obtain ⟨u,w₁,hu,hw₁⟩ := integral_reduce_descend (X:=X) sur _ _ d d' (traceCurveExtension D k).affine.toRingHom
    (eq_of_heq hd) (transport_plane_affine_base k D) (transport_plane_affine _) (transport_plane_affine_kernel D k sur) l
  obtain ⟨v,w₂,hv,hw₂⟩ := integral_reduce_descend (X:=Y) sur _ _ b b' (traceCurveExtension D k).infinity.toRingHom
    (eq_of_heq hb) (transport_plane_infinity_base k D) (transport_plane_infinity _) (transport_plane_infinity_kernel D k sur) r
  let E := D.map (algebraMap B k)
  let t := traceCurveExtension D k
  obtain ⟨wl,hwl⟩ := integral_reduce_algebra sur t.affine l u w₁ hu hw₁
  obtain ⟨wr,hwr⟩ := integral_reduce_algebra sur t.infinity r v w₂ hv hw₂
  obtain ⟨s,hs⟩ := integral_reduction_map (U:=H) (V:=S) t.affine.toRingHom (c*d) (c'*d')
    (by rw [map_mul]; exact congrArg₂ (· * ·) (eq_of_heq hc) (eq_of_heq hd))
  have su := integral_reduce_tri d t.affine.toRingHom u s hu (by
    intro a
    rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,hs])
  let p := (algebraMap J H).comp (algebraMap (pdAffineIntersection D) J)
  let q := (algebraMap M S).comp (algebraMap (pdAffineIntersection E) M)
  have sp : s.comp p = q.comp t.both.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (traceFrobY D))
    apply RingHom.ext
    intro a
    change s (p (algebraMap _ _ a)) = q (t.both (algebraMap _ _ a))
    rw [t.left]
    unfold p q
    rw [RingHom.comp_apply,RingHom.comp_apply,← IsScalarTower.algebraMap_apply D.CoordinateRing (pdAffineIntersection D) J,
      ← IsScalarTower.algebraMap_apply E.CoordinateRing (pdAffineIntersection E) M,
      ← IsScalarTower.algebraMap_apply D.CoordinateRing J H,← IsScalarTower.algebraMap_apply E.CoordinateRing M S]
    exact hs a
  have sv := integral_reduce_tri b t.infinity.toRingHom v s hv (by
    intro a
    have e := DFunLike.congr_fun sp (traceTransportOverlapMap D a)
    change s (p (traceTransportOverlapMap D a)) = q (t.both (traceTransportOverlapMap D a)) at e
    rw [t.right] at e
    change s (algebraMap J H (algebraMap (pdAffineIntersection D) J
      (algebraMap (pdInfinityRing D) (pdAffineIntersection D) a))) =
      algebraMap M S (algebraMap (pdAffineIntersection E) M
      (algebraMap (pdInfinityRing E) (pdAffineIntersection E) (t.infinity a))) at e
    rw [← IsScalarTower.algebraMap_apply (pdInfinityRing D) (pdAffineIntersection D) J,
      ← IsScalarTower.algebraMap_apply (pdInfinityRing E) (pdAffineIntersection E) M,
      IsScalarTower.algebraMap_apply (pdInfinityRing D) V J,
      IsScalarTower.algebraMap_apply (pdInfinityRing E) Y M,
      ← IsScalarTower.algebraMap_apply V J H,← IsScalarTower.algebraMap_apply Y M S] at e
    exact e)
  let a := (IsScalarTower.toAlgHom k X S).comp wl
  have left (x) : s (h (algebraMap D.CoordinateRing (pdAffineIntersection D) x)) = a (t.affine x) := by
    rw [hl,su,hwl]; rfl
  have unit : IsUnit (a (traceFrobY E)) := by
    change IsUnit (a (traceFrobY (D.map (algebraMap B k))))
    rw [← t.y,← left]
    exact ((IsLocalization.Away.algebraMap_isUnit (traceFrobY D) (S:=pdAffineIntersection D)).map h).map s
  let wh : pdAffineIntersection E →ₐ[k] S := IsLocalization.Away.liftAlgHom (traceFrobY E) (f:=a) unit
  have wu (x) : wh (algebraMap E.CoordinateRing (pdAffineIntersection E) x) = algebraMap X S (wl x) :=
    IsLocalization.Away.lift_eq _ (g:=a.toRingHom) unit x
  have sh : s.comp h.toRingHom = wh.toRingHom.comp t.both.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (traceFrobY D))
    apply RingHom.ext
    intro x
    change s (h (algebraMap _ _ x)) = wh (t.both (algebraMap _ _ x))
    rw [left,t.left,wu]; rfl
  refine ⟨wl,wr,wh,u,v,wu,?_,hu,hv,?_,?_⟩
  · intro x
    obtain ⟨P,hP⟩ := transport_plane_infinity E x
    obtain ⟨Q,rfl⟩ := MvPolynomial.map_surjective (algebraMap B k) sur P
    have hx : t.infinity (MvPolynomial.eval₂Hom (algebraMap B (pdInfinityRing D))
        ![traceFrobT D,traceFrobZ D] Q) = x := (transport_plane_infinity_base k D Q).trans hP
    rw [← hx,← t.right,← hwr,← sv,← hr]
    exact (DFunLike.congr_fun sh _).symm
  · intro a
    rw [hwl]
    apply congrArg wl
    fin_cases a
    · exact t.x
    · exact t.y
  · intro a
    rw [hwr]
    apply congrArg wr
    fin_cases a
    · exact t.t
    · exact t.z
#print axioms integral_reduce_glued
end Q484.Crystal
