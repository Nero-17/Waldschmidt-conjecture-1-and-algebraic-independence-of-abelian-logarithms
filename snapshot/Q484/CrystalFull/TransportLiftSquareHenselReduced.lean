import Q484.CrystalFull.TransportLiftSquareHenselScalar
namespace Q484.Crystal
universe u
variable {R U S T : Type u} [CommRing R] [CommRing U] [CommRing S] [CommRing T]
    [Algebra R U] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (ρ : U →ₐ[R] T) (sur : Function.Surjective ρ) (nil : ∀ z, ρ z = 0 → IsNilpotent z)
include sur nil
set_option maxHeartbeats 180000
omit sur nil in
noncomputable def transportScalarComposite {B C : Type u} [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] [Algebra S C] [IsScalarTower R S C]
    (f : B →ₐ[R] C) (g : C →ₐ[S] T) : B →ₐ[R] T := (g.restrictScalars R).comp f

theorem transport_hensel_affine_reduced (φ : (W.map (algebraMap R S)).CoordinateRing →ₐ[S] T) :
    ∃ F : W.CoordinateRing →ₐ[R] U,
      (∀ z, ρ (F z) = φ ((traceCurveExtension W S).affine z)) ∧
      ρ (F (traceFrobX W)) = φ (traceFrobX (W.map (algebraMap R S))) ∧
      ρ (F (traceFrobY W)) = φ (traceFrobY (W.map (algebraMap R S))) := by
  obtain ⟨F,h⟩ := transport_hensel_affine_scalar W ρ sur nil
    (transportScalarComposite (traceCurveExtension W S).affine φ)
  have hc (z : W.CoordinateRing) : ρ (F z) = φ ((traceCurveExtension W S).affine z) := h z
  exact ⟨F,hc,(hc (traceFrobX W)).trans (congrArg φ (traceCurveExtension W S).x),
    (hc (traceFrobY W)).trans (congrArg φ (traceCurveExtension W S).y)⟩
#print axioms transport_hensel_affine_reduced

theorem transport_hensel_infinity_reduced (φ : (pdInfinityRing (W.map (algebraMap R S))) →ₐ[S] T) :
    ∃ F : (pdInfinityRing W) →ₐ[R] U,
      (∀ z, ρ (F z) = φ ((traceCurveExtension W S).infinity z)) ∧
      ρ (F (traceFrobT W)) = φ (traceFrobT (W.map (algebraMap R S))) ∧
      ρ (F (traceFrobZ W)) = φ (traceFrobZ (W.map (algebraMap R S))) := by
  obtain ⟨F,h⟩ := transport_hensel_infinity_scalar W ρ sur nil
    (transportScalarComposite (traceCurveExtension W S).infinity φ)
  have hc (z : (pdInfinityRing W)) : ρ (F z) = φ ((traceCurveExtension W S).infinity z) := h z
  exact ⟨F,hc,(hc (traceFrobT W)).trans (congrArg φ (traceCurveExtension W S).t),
    (hc (traceFrobZ W)).trans (congrArg φ (traceCurveExtension W S).z)⟩
#print axioms transport_hensel_infinity_reduced

end Q484.Crystal
