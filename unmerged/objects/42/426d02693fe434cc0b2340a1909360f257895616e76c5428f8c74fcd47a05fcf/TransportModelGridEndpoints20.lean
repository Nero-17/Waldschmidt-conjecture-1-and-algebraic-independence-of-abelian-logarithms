import Q484.CrystalFull.TransportPowerKillCoords
import Q484.Crystal.TraceTransportActionOverlap
import Q484.Crystal.TraceTransportOpen
import Q484.Crystal.TraceTransportULift
namespace Q484.CrystalFull
open Q484.Crystal
universe u
set_option maxHeartbeats 3000000

theorem pdModelGridEndpoints20 {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (W : WeierstrassCurve.Affine R) [W.IsElliptic] {I : Ideal S}
    (nil : ∀ x ∈ I, IsNilpotent x) (l : W.CoordinateRing →ₐ[R] S)
    (r : pdInfinityRing W →ₐ[R] S)
    (ht : Ideal.Quotient.mk I (r (traceFrobT W)) =
      Ideal.Quotient.mk I (l (traceFrobX W)) * Ideal.Quotient.mk I (r (traceFrobZ W)))
    (hy : Ideal.Quotient.mk I (l (traceFrobY W)) * Ideal.Quotient.mk I (r (traceFrobZ W)) = 1) :
    ∃ l' r' : pdAffineIntersection W →ₐ[R] S,
      l'.comp (IsScalarTower.toAlgHom R W.CoordinateRing (pdAffineIntersection W)) = l ∧
      r'.comp (IsScalarTower.toAlgHom R (pdInfinityRing W) (pdAffineIntersection W)) = r ∧
      ∀ x, l' x - r' x ∈ I := by
  letI := trace_transport_overlap_localization W
  obtain ⟨z,hz,_⟩ := trace_transport_open_lift I nil _ _ hy
  obtain ⟨y,hu,_⟩ := trace_transport_open_lift I nil _ _ ((mul_comm _ _).trans hy)
  have uy : IsUnit (l (traceFrobY W)) := IsUnit.of_mul_eq_one_right z ((mul_comm _ _).trans hz)
  have uz : IsUnit (r (traceFrobZ W)) := IsUnit.of_mul_eq_one_right y ((mul_comm _ _).trans hu)
  let l' : pdAffineIntersection W →ₐ[R] S :=
    IsLocalization.Away.liftAlgHom (traceFrobY W) (f := l) uy
  let r' : pdAffineIntersection W →ₐ[R] S :=
    IsLocalization.Away.liftAlgHom (traceFrobZ W) (f := r) uz
  have left (x : W.CoordinateRing) : l' (algebraMap _ (pdAffineIntersection W) x) = l x :=
    IsLocalization.Away.lift_eq _ (show IsUnit (l.toRingHom (traceFrobY W)) from uy) x
  have right (x : pdInfinityRing W) : r' (algebraMap _ (pdAffineIntersection W) x) = r x :=
    IsLocalization.Away.lift_eq _ (show IsUnit (r.toRingHom (traceFrobZ W)) from uz) x
  refine ⟨l',r',AlgHom.ext left,AlgHom.ext right,?_⟩
  let π := Ideal.Quotient.mkₐ R I
  have t := congrArg (fun a => π (r' a)) (trace_transport_overlap_coordinates W).1
  have h := congrArg (fun a => π (r' a)) (trace_transport_overlap_coordinates W).2
  change π (r' (algebraMap _ _ (traceFrobT W))) =
    π (r' (algebraMap _ _ (traceFrobX W) * algebraMap _ _ (traceFrobZ W))) at t
  change π (r' (algebraMap _ _ (traceFrobY W) * algebraMap _ _ (traceFrobZ W))) =
    π (r' 1) at h
  rw [right,map_mul,right,map_mul] at t
  rw [map_mul,right,map_mul,map_one,map_one] at h
  obtain ⟨ex,ey⟩ := transport_power_overlap_eq ht hy t h
  have eq : π.comp l' = π.comp r' := by
    apply IsLocalization.algHom_ext (Submonoid.powers (traceFrobY W))
    apply trace_transport_u_ext W
    · change π (l' (algebraMap _ _ (traceFrobX W))) = _
      rw [left]
      exact ex
    · change π (l' (algebraMap _ _ (traceFrobY W))) = _
      rw [left]
      exact ey
  intro x
  exact Ideal.Quotient.eq.mp (DFunLike.congr_fun eq x)

#print axioms pdModelGridEndpoints20
end Q484.CrystalFull

