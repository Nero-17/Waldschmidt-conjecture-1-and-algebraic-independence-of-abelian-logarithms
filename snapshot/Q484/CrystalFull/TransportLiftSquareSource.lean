import Q484.CrystalFull.TransportLiftSquareHenselReduced
namespace Q484.Crystal
open WeierstrassCurve
universe u
variable {R S U X : Type u} [CommRing R] [CommRing S] [CommRing U] [CommRing X]
  [Algebra R S] [Algebra R U] [Algebra R X] [Algebra S X] [IsScalarTower R S X]
set_option maxHeartbeats 1000000

theorem transport_source_affine (W : WeierstrassCurve.Affine R)
    (f : W.CoordinateRing →ₐ[R] U) (p : U →ₐ[R] X) :
    ∃ al : (W.map (algebraMap R S)).CoordinateRing →ₐ[S] X,
      ∀ z, al ((traceCurveExtension W S).affine z) = p (f z) := by
  let a := p.comp f
  have eq := (trace_transport_frob_basis_affine W).map a.toRingHom
  have h : ((W.map (algebraMap R S)).map (algebraMap S X)).Equation
      (a (traceFrobX W)) (a (traceFrobY W)) := by
    simpa only [Affine.equation_iff',Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,
      AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply R S X] using eq
  obtain ⟨al,hx,hy⟩ := trace_transport_u_lift (W.map (algebraMap R S)) _ _ h
  have he : transportScalarComposite (traceCurveExtension W S).affine al = a := by
    apply trace_transport_u_ext W
    · change al ((traceCurveExtension W S).affine (traceFrobX W)) = _
      rw [(traceCurveExtension W S).x]
      exact hx
    · change al ((traceCurveExtension W S).affine (traceFrobY W)) = _
      rw [(traceCurveExtension W S).y]
      exact hy
  exact ⟨al,fun z => DFunLike.congr_fun he z⟩

theorem transport_source_infinity (W : WeierstrassCurve.Affine R)
    (f : pdInfinityRing W →ₐ[R] U) (p : U →ₐ[R] X) :
    ∃ ar : pdInfinityRing (W.map (algebraMap R S)) →ₐ[S] X,
      ∀ z, ar ((traceCurveExtension W S).infinity z) = p (f z) := by
  let a := p.comp f
  have eq := congrArg a (trace_transport_frob_basis_infinity W)
  have h : pdInfinityEq (W.map (algebraMap R S)) (a (traceFrobT W)) (a (traceFrobZ W)) = 0 := by
    simpa only [pdInfinityEq,Algebra.algebraMap_self_apply,map_add,map_mul,map_sub,map_pow,
      map_zero,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply R S X] using eq
  obtain ⟨ar,ht,hz⟩ := trace_infinity_point (W.map (algebraMap R S)) _ _ h
  have he : transportScalarComposite (traceCurveExtension W S).infinity ar = a := by
    apply trace_infinity_ext W
    · change ar ((traceCurveExtension W S).infinity (traceFrobT W)) = _
      rw [(traceCurveExtension W S).t]
      exact ht
    · change ar ((traceCurveExtension W S).infinity (traceFrobZ W)) = _
      rw [(traceCurveExtension W S).z]
      exact hz
  exact ⟨ar,fun z => DFunLike.congr_fun he z⟩
#print axioms transport_source_affine
#print axioms transport_source_infinity
end Q484.Crystal
