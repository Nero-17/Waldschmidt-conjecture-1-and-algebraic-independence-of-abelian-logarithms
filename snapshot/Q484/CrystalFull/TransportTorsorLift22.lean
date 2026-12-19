import Q484.Crystal.TraceTransportNewton
import Q484.Crystal.TraceTransportUUnique
import Q484.Crystal.TraceTransportULift

namespace Q484.CrystalFull
open Q484.Crystal Polynomial WeierstrassCurve
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

theorem torsorLift22 (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (I : Ideal A) (nil : ∀ z ∈ I, IsNilpotent z)
    (f : W.CoordinateRing →ₐ[R] A ⧸ I) :
    ∃ F : W.CoordinateRing →ₐ[R] A, (Ideal.Quotient.mkₐ R I).comp F = f := by
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (f (AdjoinRoot.of W.polynomial X))
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (f (AdjoinRoot.root W.polynomial))
  have eq := trace_transport_u_equation W f
  rw [← ha,← hb] at eq
  have sm := smooth_partials_coprime (W.map (algebraMap R (A ⧸ I))) eq
  rw [Affine.equation_iff'] at eq
  have red (r : R) : Ideal.Quotient.mk I (algebraMap R A r) =
      algebraMap R (A ⧸ I) r := (Ideal.Quotient.mkₐ R I).commutes r
  have lift : ∃ x y : A, Ideal.Quotient.mk I x = Ideal.Quotient.mk I a ∧
      Ideal.Quotient.mk I y = Ideal.Quotient.mk I b ∧
      (W.map (algebraMap R A)).Equation x y := by
    apply trace_transport_newton I nil
    · apply Ideal.Quotient.eq_zero_iff_mem.mp
      simpa only [map_add,map_mul,map_sub,map_pow,Affine.map,map_a₁,map_a₂,map_a₃,
        map_a₄,map_a₆,red] using eq
    · simpa only [map_add,map_mul,map_sub,map_pow,map_ofNat,Affine.map,map_a₁,map_a₂,
        map_a₃,map_a₄,red] using sm
  obtain ⟨x,y,hx,hy,hxy⟩ := lift
  obtain ⟨F,hF,hG⟩ := trace_transport_u_lift W x y hxy
  refine ⟨F,trace_transport_u_ext W _ _ ?_ ?_⟩
  · rw [AlgHom.comp_apply,hF]
    exact hx.trans ha
  · rw [AlgHom.comp_apply,hG]
    exact hy.trans hb

#print axioms torsorLift22
end Q484.CrystalFull
