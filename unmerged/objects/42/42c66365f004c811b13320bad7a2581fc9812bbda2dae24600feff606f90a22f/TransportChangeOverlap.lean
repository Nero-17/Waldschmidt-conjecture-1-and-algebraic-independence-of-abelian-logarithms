import Q484.CrystalFull.TransportChangeCharts
import Q484.Crystal.TraceTransportActionOverlap

namespace Q484.Crystal
open Polynomial WeierstrassCurve
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (E : WeierstrassCurve R) (v : VariableChange R)
local notation "ι" => algebraMap R S
set_option maxHeartbeats 2400000

theorem transport_change_overlap (x y t z u : S)
    (ht : t = x*z) (hz : y*z = 1) (hu : transportDen v t z*u = 1)
    (f : (v • E).toAffine.CoordinateRing →ₐ[R] S)
    (g : pdInfinityRing (v • E).toAffine →ₐ[R] S)
    (fx : f (traceFrobX (v • E).toAffine) = (ι (↑v.u⁻¹ : R))^2*(x-ι v.r))
    (fy : f (traceFrobY (v • E).toAffine) = (ι (↑v.u⁻¹ : R))^3*(y-ι v.s*(x-ι v.r)-ι v.t))
    (gt : g (traceFrobT (v • E).toAffine) = (ι (↑v.u⁻¹ : R))^2*(t-ι v.r*z)*u)
    (gz : g (traceFrobZ (v • E).toAffine) = z*u) :
    let W := (v • E).toAffine
    ∃ h : pdAffineIntersection W →ₐ[R] S,
      (∀ a, h (algebraMap W.CoordinateRing (pdAffineIntersection W) a) = f a) ∧
      ∀ b, h (traceTransportOverlapMap W b) = g b := by
  intro W
  have inv : f (traceFrobY W) * g (traceFrobZ W) = 1 := by
    rw [fy,gz]
    unfold transportDen at hu
    rw [ht] at hu
    linear_combination hu + (ι (↑v.u⁻¹ : R))^3*u*hz
  have prod : f (traceFrobX W) * g (traceFrobZ W) = g (traceFrobT W) := by
    rw [fx,gz,gt,ht]
    ring
  have unit : IsUnit (f (traceFrobY W)) := isUnit_iff_exists_inv.mpr ⟨_,inv⟩
  let h : pdAffineIntersection W →ₐ[R] S := IsLocalization.Away.liftAlgHom _ unit
  have hf (a : W.CoordinateRing) :
      h (algebraMap W.CoordinateRing (pdAffineIntersection W) a) = f a := IsLocalization.Away.lift_eq (traceFrobY W) (g := f.toRingHom) unit a
  refine ⟨h,hf,?_⟩
  obtain ⟨tx,yz⟩ := trace_transport_overlap_coordinates W
  have zi : h (traceTransportOverlapMap W (traceFrobZ W)) = g (traceFrobZ W) := by
    apply unit.mul_left_cancel
    rw [inv,← hf,← map_mul]
    exact (congrArg h yz).trans (map_one h)
  have ti : h (traceTransportOverlapMap W (traceFrobT W)) = g (traceFrobT W) := by
    change h (pdInfX W (pdAffineIntersection W)) = _
    rw [tx,map_mul]
    change h (algebraMap W.CoordinateRing _ (traceFrobX W)) *
      h (traceTransportOverlapMap W (traceFrobZ W)) = _
    rw [hf,zi,prod]
  have eq : h.comp (traceTransportOverlapMap W) = g :=
    AdjoinRoot.algHom_ext' (Polynomial.algHom_ext ti) zi
  exact fun b => DFunLike.congr_fun eq b

end Q484.Crystal


