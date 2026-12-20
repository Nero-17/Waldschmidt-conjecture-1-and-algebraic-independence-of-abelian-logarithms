import Q484.CrystalFull.TransportLiftSquareHensel
import Q484.Crystal.TraceTransportCanonical
namespace Q484.Crystal
universe u
variable {R U S T : Type u} [CommRing R] [CommRing U] [CommRing S] [CommRing T]
    [Algebra R U] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (ρ : U →ₐ[R] T) (sur : Function.Surjective ρ) (nil : ∀ z, ρ z = 0 → IsNilpotent z)
include sur nil
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 150000
theorem transport_hensel_transfer {B : Type u} [CommRing B] [Algebra R B]
    (lift : ∀ J : Ideal U, (∀ z ∈ J, IsNilpotent z) → ∀ f : B →ₐ[R] (U ⧸ J),
      ∃ F : B →ₐ[R] U, (Ideal.Quotient.mkₐ R J).comp F = f) (f : B →ₐ[R] T) :
    ∃ F : B →ₐ[R] U, ∀ z, ρ (F z) = f z := by
  let J := RingHom.ker ρ.toRingHom
  let e : (U ⧸ J) ≃ₐ[R] T := Ideal.quotientKerAlgEquivOfSurjective sur
  obtain ⟨F,eq⟩ := lift J (fun z hz => nil z hz) (e.symm.toAlgHom.comp f)
  refine ⟨F, fun z => ?_⟩
  have hz : Ideal.Quotient.mk J (F z) = e.symm (f z) := DFunLike.congr_fun eq z
  have he (x : U) : ρ x = e (Ideal.Quotient.mk J x) := rfl
  rw [he,hz,e.apply_symm_apply]
#print axioms transport_hensel_transfer

theorem transport_hensel_affine_scalar (φ : (W.map (algebraMap R S)).CoordinateRing →ₐ[S] T) :
    ∃ F : W.CoordinateRing →ₐ[R] U,
      (∀ z, ρ (F z) = φ ((traceCurveExtension W S).affine z)) ∧
      ρ (F (traceFrobX W)) = φ (traceFrobX (W.map (algebraMap R S))) ∧
      ρ (F (traceFrobY W)) = φ (traceFrobY (W.map (algebraMap R S))) := by
  let f := (φ.restrictScalars R).comp (traceCurveExtension W S).affine
  obtain ⟨F,h⟩ := transport_hensel_transfer ρ sur nil (fun J n a => by
    obtain ⟨F,hx,hy⟩ := transport_hensel_affine W J n a
    exact ⟨F,trace_transport_u_ext W ((Ideal.Quotient.mkₐ R J).comp F) a hx hy⟩) f
  exact ⟨F,h,(h (traceFrobX W)).trans (congrArg φ (traceCurveExtension W S).x),
    (h (traceFrobY W)).trans (congrArg φ (traceCurveExtension W S).y)⟩
#print axioms transport_hensel_affine_scalar

theorem transport_hensel_infinity_scalar (φ : (pdInfinityRing (W.map (algebraMap R S))) →ₐ[S] T) :
    ∃ F : (pdInfinityRing W) →ₐ[R] U,
      (∀ z, ρ (F z) = φ ((traceCurveExtension W S).infinity z)) ∧
      ρ (F (traceFrobT W)) = φ (traceFrobT (W.map (algebraMap R S))) ∧
      ρ (F (traceFrobZ W)) = φ (traceFrobZ (W.map (algebraMap R S))) := by
  let f := (φ.restrictScalars R).comp (traceCurveExtension W S).infinity
  obtain ⟨F,h⟩ := transport_hensel_transfer ρ sur nil (fun J n a => by
    obtain ⟨F,hx,hy⟩ := transport_hensel_infinity W J n a
    exact ⟨F,trace_infinity_ext W ((Ideal.Quotient.mkₐ R J).comp F) a hx hy⟩) f
  exact ⟨F,h,(h (traceFrobT W)).trans (congrArg φ (traceCurveExtension W S).t),
    (h (traceFrobZ W)).trans (congrArg φ (traceCurveExtension W S).z)⟩
#print axioms transport_hensel_infinity_scalar

end Q484.Crystal





