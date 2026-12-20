import Q484.CrystalFull.TransportSourceOverlap
namespace Q484.Crystal
open WeierstrassCurve
universe u
variable {R U V H L : Type u} [CommRing R] [CommRing U] [CommRing V] [CommRing H]
  [CommRing L] [Algebra R U] [Algebra R V] [Algebra R H] [Algebra R L]
  [Algebra U H] [Algebra V H] [IsScalarTower R U H] [IsScalarTower R V H]
set_option maxHeartbeats 1400000
theorem transport_integral_maps_affine (W : WeierstrassCurve.Affine R)
    (i : W.CoordinateRing →ₐ[R] L) (j : U →ₐ[R] L) (inj : Function.Injective j)
    (xx : i (traceFrobX W) ∈ Set.range j) (yy : i (traceFrobY W) ∈ Set.range j) :
    ∃ f : W.CoordinateRing →ₐ[R] U, ∀ a, j (f a) = i a := by
  obtain ⟨x,hx⟩ := xx
  obtain ⟨y,hy⟩ := yy
  have eq := (trace_transport_frob_basis_affine W).map i.toRingHom
  have h : (W.map (algebraMap R U)).Equation x y := by
    rw [Affine.equation_iff']
    apply inj
    simpa only [Affine.equation_iff',Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,
      map_zero,map_add,map_mul,map_pow,map_sub,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
      AlgHom.commutes,hx,hy] using eq
  obtain ⟨f,fx,fy⟩ := trace_transport_u_lift W x y h
  have he : j.comp f = i := trace_transport_u_ext W _ _
    ((congrArg j fx).trans hx) ((congrArg j fy).trans hy)
  exact ⟨f,fun a => DFunLike.congr_fun he a⟩

theorem transport_integral_maps_infinity (W : WeierstrassCurve.Affine R)
    (i : pdInfinityRing W →ₐ[R] L) (j : V →ₐ[R] L) (inj : Function.Injective j)
    (tt : i (traceFrobT W) ∈ Set.range j) (zz : i (traceFrobZ W) ∈ Set.range j) :
    ∃ g : pdInfinityRing W →ₐ[R] V, ∀ a, j (g a) = i a := by
  obtain ⟨t,ht⟩ := tt
  obtain ⟨z,hz⟩ := zz
  have eq := congrArg i (trace_transport_frob_basis_infinity W)
  have h : pdInfinityEq W t z = 0 := by
    apply inj
    simpa only [pdInfinityEq,Algebra.algebraMap_self_apply,map_add,map_mul,map_sub,map_pow,
      Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,map_zero,AlgHom.commutes,ht,hz] using eq
  obtain ⟨g,gt,gz⟩ := trace_infinity_point W t z h
  have he : j.comp g = i := trace_infinity_ext W _ _
    ((congrArg j gt).trans ht) ((congrArg j gz).trans hz)
  exact ⟨g,fun a => DFunLike.congr_fun he a⟩
#print axioms transport_integral_maps_affine
#print axioms transport_integral_maps_infinity
end Q484.Crystal
