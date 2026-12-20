import Q484.CrystalFull.TransportIntegralInjectAux
namespace Q484.Crystal
open Polynomial WeierstrassCurve.Affine
variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
variable (W : WeierstrassCurve.Affine R)
local notation "V" => (W.map (algebraMap R K))
local notation "M" => WeierstrassCurve.Affine.FunctionField (W.map (algebraMap R K))
set_option maxHeartbeats 2000000
theorem transport_integral_affine_range [Algebra R M] (tower : ∀ a : R, algebraMap K M (algebraMap R K a) = algebraMap R M a) :
    ∃ i : W.CoordinateRing →ₐ[R] M, Function.Injective i ∧
      i (traceFrobX W) = traceGenericX V ∧ i (traceFrobY W) = traceGenericY V ∧
      i.range = Algebra.adjoin R ({traceGenericX V,traceGenericY V} : Set M) := by
  exact transport_integral_affine_range_aux W
    (IsScalarTower.toAlgHom K (W.map (algebraMap R K)).CoordinateRing M)
    (IsFractionRing.injective (W.map (algebraMap R K)).CoordinateRing M) tower
#print axioms transport_integral_affine_range
end Q484.Crystal
