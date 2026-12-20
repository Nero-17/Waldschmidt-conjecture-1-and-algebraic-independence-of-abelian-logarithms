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
set_option maxHeartbeats 120000

theorem transport_hensel_affine_scalar (φ : (W.map (algebraMap R S)).CoordinateRing →ₐ[S] T) :
    ∃ F : W.CoordinateRing →ₐ[R] U,
      (∀ z, ρ (F z) = φ ((traceCurveExtension W S).affine z)) ∧
      ρ (F (traceFrobX W)) = φ (traceFrobX (W.map (algebraMap R S))) ∧
      ρ (F (traceFrobY W)) = φ (traceFrobY (W.map (algebraMap R S))) := by
  let J := RingHom.ker ρ.toRingHom
  let e : (U ⧸ J) ≃ₐ[R] T := Ideal.quotientKerAlgEquivOfSurjective sur
  let f := (φ.restrictScalars R).comp (traceCurveExtension W S).affine
  obtain ⟨F,hx,hy⟩ := transport_hensel_affine W J (fun z hz => nil z hz)
    (e.symm.toAlgHom.comp f)
  have h (z : W.CoordinateRing) : ρ (F z) = f z := by
    have eq : (Ideal.Quotient.mkₐ R J).comp F = e.symm.toAlgHom.comp f :=
      trace_transport_u_ext W _ _ hx hy
    have hz : Ideal.Quotient.mk J (F z) = e.symm (f z) := DFunLike.congr_fun eq z
    have he (x : U) : ρ x = e (Ideal.Quotient.mk J x) := rfl
    rw [he,hz,e.apply_symm_apply]
  exact ⟨F,h,(h _).trans (congrArg φ (traceCurveExtension W S).x),
    (h _).trans (congrArg φ (traceCurveExtension W S).y)⟩
#print axioms transport_hensel_affine_scalar

theorem transport_hensel_infinity_scalar (φ : (pdInfinityRing (W.map (algebraMap R S))) →ₐ[S] T) :
    ∃ F : (pdInfinityRing W) →ₐ[R] U,
      (∀ z, ρ (F z) = φ ((traceCurveExtension W S).infinity z)) ∧
      ρ (F (traceFrobT W)) = φ (traceFrobT (W.map (algebraMap R S))) ∧
      ρ (F (traceFrobZ W)) = φ (traceFrobZ (W.map (algebraMap R S))) := by
  let J := RingHom.ker ρ.toRingHom
  let e : (U ⧸ J) ≃ₐ[R] T := Ideal.quotientKerAlgEquivOfSurjective sur
  let f := (φ.restrictScalars R).comp (traceCurveExtension W S).infinity
  obtain ⟨F,hx,hy⟩ := transport_hensel_infinity W J (fun z hz => nil z hz)
    (e.symm.toAlgHom.comp f)
  have h (z : (pdInfinityRing W)) : ρ (F z) = f z := by
    have eq : (Ideal.Quotient.mkₐ R J).comp F = e.symm.toAlgHom.comp f :=
      trace_infinity_ext W _ _ hx hy
    have hz : Ideal.Quotient.mk J (F z) = e.symm (f z) := DFunLike.congr_fun eq z
    have he (x : U) : ρ x = e (Ideal.Quotient.mk J x) := rfl
    rw [he,hz,e.apply_symm_apply]
  exact ⟨F,h,(h _).trans (congrArg φ (traceCurveExtension W S).t),
    (h _).trans (congrArg φ (traceCurveExtension W S).z)⟩
#print axioms transport_hensel_infinity_scalar

end Q484.Crystal


