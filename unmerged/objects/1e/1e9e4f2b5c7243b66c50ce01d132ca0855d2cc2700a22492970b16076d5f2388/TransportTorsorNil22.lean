import Q484.Crystal.TraceTransportInfinityGraph
import Q484.Crystal.TraceTransportInfinitySmooth
import Q484.Crystal.PDTaylor

namespace Q484.CrystalFull
open Q484.Crystal Polynomial WeierstrassCurve
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

theorem torsorLiftInfinityNil22 (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    {I : Ideal A} (nil : ∀ z ∈ I, IsNilpotent z)
    (f : pdInfinityRing W →ₐ[R] A ⧸ I) :
    ∃ F : pdInfinityRing W →ₐ[R] A, (Ideal.Quotient.mkₐ R I).comp F = f := by
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (f (AdjoinRoot.of (pdInfinityPolynomial W) X))
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (f (AdjoinRoot.root (pdInfinityPolynomial W)))
  have eq := trace_infinity_image W f
  rw [← ha,← hb] at eq
  have hi : pdInfinityEq (W.map (algebraMap R (A ⧸ I)))
      (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b) = 0 := by
    simpa only [pdInfinityEq,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,
      Algebra.algebraMap_self_apply] using eq
  have sm := trace_transport_inf_smooth (W.map (algebraMap R (A ⧸ I))) _ _ hi
  have red (r : R) : Ideal.Quotient.mk I (algebraMap R A r) =
      algebraMap R (A ⧸ I) r := (Ideal.Quotient.mkₐ R I).commutes r
  have lift : ∃ x z : A, Ideal.Quotient.mk I x = Ideal.Quotient.mk I a ∧
      Ideal.Quotient.mk I z = Ideal.Quotient.mk I b ∧
      pdInfinityEq (W.map (algebraMap R A)) x z = 0 := by
    apply trace_transport_newton_inf I nil
    · apply Ideal.Quotient.eq_zero_iff_mem.mp
      simpa only [pdInfinityEq,Algebra.algebraMap_self_apply,map_add,map_mul,map_sub,map_pow,
        Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,red] using hi
    · simpa only [pdInfinityFx,pdInfinityFz,Algebra.algebraMap_self_apply,map_add,map_mul,
        map_sub,map_pow,map_one,map_ofNat,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,red] using sm
  obtain ⟨x,z,hx,hz,hxz⟩ := lift
  obtain ⟨F,hF,hG⟩ := trace_infinity_point W x z (by
    simpa only [pdInfinityEq,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,
      Algebra.algebraMap_self_apply] using hxz)
  refine ⟨F,trace_infinity_ext W _ _ ?_ ?_⟩
  · rw [AlgHom.comp_apply,hF]
    exact hx.trans ha
  · rw [AlgHom.comp_apply,hG]
    exact hz.trans hb

theorem torsorMappedNil22 {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {I : Ideal R} {p n : ℕ} (hm : I = Ideal.span {(p:R)}) (hn : (p:R)^n = 0) :
    ∀ z ∈ I.map (algebraMap R A), IsNilpotent z := by
  intro z hz
  rw [hm, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hz
  obtain ⟨a, rfl⟩ := hz
  refine ⟨n, ?_⟩
  rw [mul_pow, ← map_pow, hn, map_zero, zero_mul]

#print axioms torsorMappedNil22

#print axioms torsorLiftInfinityNil22
end Q484.CrystalFull

