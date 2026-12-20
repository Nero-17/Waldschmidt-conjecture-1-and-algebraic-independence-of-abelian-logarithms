import Q484.CrystalFull.TransportPlaneKernel
import Q484.CrystalFull.TransportPowerKillNatural
namespace Q484.Crystal
open MvPolynomial
universe u
variable {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
set_option maxHeartbeats 2000000
theorem transport_reference_polynomial_kernel {B : Type u} [CommRing B] [Algebra R B]
    (I : Ideal R) (ker : RingHom.ker (algebraMap R K) ≤ I)
    (x : Fin 2 → B) (P : MvPolynomial (Fin 2) R) (h : map (algebraMap R K) P = 0) :
    eval₂ (algebraMap R B) x P ∈ I.map (algebraMap R B) := by
  have hc (i : Fin 2 →₀ ℕ) : P.coeff i ∈ I := by
    apply ker
    rw [RingHom.mem_ker,← coeff_map,h,coeff_zero]
  rw [as_sum P,eval₂_sum]
  apply Ideal.sum_mem
  intro i _
  rw [eval₂_monomial]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hc i))

theorem transport_reference_curve_kernel (W : WeierstrassCurve.Affine R)
    (I : Ideal R) (sur : Function.Surjective (algebraMap R K))
    (ker : RingHom.ker (algebraMap R K) ≤ I) :
    RingHom.ker (traceCurveExtension W K).affine.toRingHom ≤ I.map (algebraMap R W.CoordinateRing) ∧
    RingHom.ker (traceCurveExtension W K).infinity.toRingHom ≤ I.map (algebraMap R (pdInfinityRing W)) := by
  constructor
  · intro z hz
    obtain ⟨P,rfl,h⟩ := transport_plane_affine_kernel W K sur z hz
    exact transport_reference_polynomial_kernel I ker _ P h
  · intro z hz
    obtain ⟨P,rfl,h⟩ := transport_plane_infinity_kernel W K sur z hz
    exact transport_reference_polynomial_kernel I ker _ P h
#print axioms transport_reference_curve_kernel
end Q484.Crystal
