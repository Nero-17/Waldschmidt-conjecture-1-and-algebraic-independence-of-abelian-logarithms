import Q484.Crystal.TraceTransportFrobAll
import Q484.Crystal.TraceTransportScalarRings
namespace Q484.Crystal
open WeierstrassCurve
variable {R U : Type*} [CommRing R] [CommRing U] [Algebra R U]
    (W : WeierstrassCurve.Affine R) [W.IsElliptic] (I : Ideal U)
    (nil : ∀ z ∈ I, IsNilpotent z)
include nil
set_option maxHeartbeats 1600000

theorem transport_hensel_affine (φ : W.CoordinateRing →ₐ[R] (U ⧸ I)) :
    ∃ F : W.CoordinateRing →ₐ[R] U,
      Ideal.Quotient.mk I (F (traceFrobX W)) = φ (traceFrobX W) ∧
      Ideal.Quotient.mk I (F (traceFrobY W)) = φ (traceFrobY W) := by
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (φ (traceFrobX W))
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (φ (traceFrobY W))
  let V := W.map (algebraMap R U)
  have h : (V.map (Ideal.Quotient.mk I)).Equation
      (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b) := by
    rw [ha,hb]
    have eq := (trace_transport_frob_basis_affine W).map φ.toRingHom
    simp only [Affine.equation_iff',Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,
      AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,AlgHom.commutes] at eq
    exact (Affine.equation_iff' _ _ _).mpr eq
  have hs := smooth_partials_coprime (V.map (Ideal.Quotient.mk I)) h
  obtain ⟨x,y,hx,hy,eq⟩ := trace_transport_newton I nil V a b (by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [Affine.equation_iff'] at h
    simpa only [map_add,map_mul,map_sub,map_pow,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆] using h)
    (by simpa only [map_add,map_mul,map_sub,map_pow,map_ofNat,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄] using hs)
  obtain ⟨F,fx,fy⟩ := trace_transport_u_lift W x y eq
  exact ⟨F,(congrArg (Ideal.Quotient.mk I) fx).trans (hx.trans ha),
    (congrArg (Ideal.Quotient.mk I) fy).trans (hy.trans hb)⟩

theorem transport_hensel_infinity (φ : pdInfinityRing W →ₐ[R] (U ⧸ I)) :
    ∃ F : pdInfinityRing W →ₐ[R] U,
      Ideal.Quotient.mk I (F (traceFrobT W)) = φ (traceFrobT W) ∧
      Ideal.Quotient.mk I (F (traceFrobZ W)) = φ (traceFrobZ W) := by
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (φ (traceFrobT W))
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (φ (traceFrobZ W))
  let V := W.map (algebraMap R U)
  have h : pdInfinityEq (V.map (Ideal.Quotient.mk I))
      (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b) = 0 := by
    rw [ha,hb]
    have eq := congrArg φ (trace_transport_frob_basis_infinity W)
    simp only [pdInfinityEq,Algebra.algebraMap_self_apply,map_add,map_mul,map_sub,map_pow,
      map_zero,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,AlgHom.commutes] at eq
    exact eq
  have hs := trace_transport_inf_smooth (V.map (Ideal.Quotient.mk I)) _ _ h
  obtain ⟨t,z,ht,hz,eq⟩ := trace_transport_newton_inf I nil V a b (by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa only [pdInfinityEq,Algebra.algebraMap_self_apply,map_add,map_mul,map_sub,map_pow,
      Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆] using h)
    (by simpa only [pdInfinityFx,pdInfinityFz,Algebra.algebraMap_self_apply,map_add,map_mul,
      map_sub,map_pow,map_one,map_ofNat,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆] using hs)
  obtain ⟨F,ft,fz⟩ := trace_infinity_point W t z (by
    simpa only [V,pdInfinityEq,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,
      Algebra.algebraMap_self_apply] using eq)
  exact ⟨F,(congrArg (Ideal.Quotient.mk I) ft).trans (ht.trans ha),
    (congrArg (Ideal.Quotient.mk I) fz).trans (hz.trans hb)⟩
#print axioms transport_hensel_affine
#print axioms transport_hensel_infinity
end Q484.Crystal
