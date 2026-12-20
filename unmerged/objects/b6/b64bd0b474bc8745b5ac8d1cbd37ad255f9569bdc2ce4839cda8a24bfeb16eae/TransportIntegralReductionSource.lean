import Q484.CrystalFull.TransportIntegralReductionDescend
namespace Q484.Crystal
universe u
set_option maxHeartbeats 3600000
theorem integral_reduce_source {B k U V X Y : Type u} [CommRing B] [Field k] [Algebra B k]
    [CommRing U] [CommRing V] [CommRing X] [CommRing Y]
    (sur : Function.Surjective (algebraMap B k)) (D : WeierstrassCurve.Affine B)
    (E : WeierstrassCurve.Affine k) (eq : D.map (algebraMap B k) = E)
    [Algebra B U] [Algebra B V] [Algebra D.CoordinateRing U] [Algebra (pdInfinityRing D) V]
    [IsScalarTower B D.CoordinateRing U] [IsScalarTower B (pdInfinityRing D) V]
    [Algebra E.CoordinateRing X] [Algebra (pdInfinityRing E) Y]
    (d : D.CoordinateRing) (b : pdInfinityRing D) (d' : E.CoordinateRing) (b' : pdInfinityRing E)
    [IsLocalization.Away d U] [IsLocalization.Away b V] [IsLocalization.Away d' X] [IsLocalization.Away b' Y]
    (hd : (traceCurveExtension D k).affine d ≍ d') (hb : (traceCurveExtension D k).infinity b ≍ b')
    (l : D.CoordinateRing →ₐ[B] U) (r : pdInfinityRing D →ₐ[B] V) :
    ∃ (wl : E.CoordinateRing →+* X) (wr : pdInfinityRing E →+* Y) (u : U →+* X) (v : V →+* Y),
      (∀ z, u (algebraMap D.CoordinateRing U z) =
        algebraMap E.CoordinateRing X (eq ▸ (traceCurveExtension D k).affine z)) ∧
      (∀ z, v (algebraMap (pdInfinityRing D) V z) =
        algebraMap (pdInfinityRing E) Y (eq ▸ (traceCurveExtension D k).infinity z)) ∧
      (∀ a, u (l (![traceFrobX D,traceFrobY D] a)) = wl (![traceFrobX E,traceFrobY E] a)) ∧
      ∀ a, v (r (![traceFrobT D,traceFrobZ D] a)) = wr (![traceFrobT E,traceFrobZ E] a) := by
  subst E
  obtain ⟨u,wl,hu,hwl⟩ := integral_reduce_descend (X:=X) sur _ _ d d' (traceCurveExtension D k).affine.toRingHom
    (eq_of_heq hd) (transport_plane_affine_base k D) (transport_plane_affine _) (transport_plane_affine_kernel D k sur) l
  obtain ⟨v,wr,hv,hwr⟩ := integral_reduce_descend (X:=Y) sur _ _ b b' (traceCurveExtension D k).infinity.toRingHom
    (eq_of_heq hb) (transport_plane_infinity_base k D) (transport_plane_infinity _) (transport_plane_infinity_kernel D k sur) r
  refine ⟨wl,wr,u,v,hu,hv,?_,?_⟩
  · intro a
    rw [hwl]
    apply congrArg wl
    fin_cases a
    · exact (traceCurveExtension D k).x
    · exact (traceCurveExtension D k).y
  · intro a
    rw [hwr]
    apply congrArg wr
    fin_cases a
    · exact (traceCurveExtension D k).t
    · exact (traceCurveExtension D k).z
#print axioms integral_reduce_source
end Q484.Crystal
