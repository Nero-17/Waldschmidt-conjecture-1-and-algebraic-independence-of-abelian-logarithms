import Q484.CrystalFull.TransportLiftSquareOpenScalar
import Q484.CrystalFull.TransportPlaneBase
namespace Q484.Crystal
open MvPolynomial
universe u
variable {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
set_option maxHeartbeats 1600000

theorem transport_open_level (W : WeierstrassCurve.Affine R)
    (sur : Function.Surjective (algebraMap R T))
    (nil : ∀ z, algebraMap R T z = 0 → IsNilpotent z)
    (b : pdInfinityRing W) (e d : W.CoordinateRing) (n : ℕ)
    (h : let f := traceCurveExtension W T
         let X := W.map (algebraMap R T)
         IsCoprime (traceFrobZ X) (f.infinity b) ∧
         IsCoprime (traceFrobY X * f.affine e) (f.affine d) ∧
         traceTransportOverlapMap X (f.infinity b) =
           algebraMap X.CoordinateRing (pdAffineIntersection X) (f.affine e) ^ 3 *
             traceTransportOverlapMap X (traceFrobZ X) ^ n) :
    IsCoprime (traceFrobZ W) b ∧ IsCoprime (traceFrobY W * e) d ∧
    IsLocalization.Away (traceFrobY W * e) (Localization.Away (traceTransportOverlapMap W b)) := by
  let f := traceCurveExtension W T
  obtain ⟨⟨s,u⟩,⟨t,v⟩⟩ := transport_curve_nil sur nil W f
  refine ⟨transport_lift_coprime f.infinity.toRingHom t v _ _ ?_,
    transport_lift_coprime f.affine.toRingHom s u _ _ ?_,
    transport_common_open sur nil W f b e n h.2.2 _⟩
  · change IsCoprime (f.infinity (traceFrobZ W)) _
    rw [f.z]
    exact h.1
  · change IsCoprime (f.affine (traceFrobY W * e)) _
    rw [map_mul,f.y]
    exact h.2.1

noncomputable def transportDenA (W : WeierstrassCurve.Affine R) (P : MvPolynomial (Fin 2) R) :=
  eval₂ (algebraMap R W.CoordinateRing) ![traceFrobX W,traceFrobY W] P
noncomputable def transportDenB (W : WeierstrassCurve.Affine R) (P : MvPolynomial (Fin 2) R) :=
  eval₂ (algebraMap R (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W] P

def TransportOpenEquation (W : WeierstrassCurve.Affine R) (b e d : MvPolynomial (Fin 2) R) (n : ℕ) :=
  IsCoprime (traceFrobZ W) (transportDenB W b) ∧
  IsCoprime (traceFrobY W * transportDenA W e) (transportDenA W d) ∧
  traceTransportOverlapMap W (transportDenB W b) =
    algebraMap W.CoordinateRing (pdAffineIntersection W) (transportDenA W e) ^ 3 *
      traceTransportOverlapMap W (traceFrobZ W) ^ n

theorem TransportOpenEquation.map_ring (W : WeierstrassCurve.Affine R)
    (b e d : MvPolynomial (Fin 2) R) (n : ℕ) (h : TransportOpenEquation W b e d n)
    (π : R →+* T) :
    TransportOpenEquation (W.map π) (map π b) (map π e) (map π d) n := by
  letI := π.toAlgebra
  obtain ⟨x,y,z,_⟩ := transport_open_scalar W (traceCurveExtension W T) _ _ _ n h.1 h.2.1 h.2.2
  simp only [transportDenA,transportDenB] at x y z
  rw [transport_plane_infinity_base] at x
  rw [transport_plane_affine_base,transport_plane_affine_base] at y
  rw [transport_plane_infinity_base,transport_plane_affine_base] at z
  exact ⟨x,y,z⟩
#print axioms transport_open_level
#print axioms TransportOpenEquation.map_ring
end Q484.Crystal

