import Q484.CrystalFull.TransportIntegralInjectCombine
import Q484.CrystalFull.TransportIntegralInjectAffine
namespace Q484.Crystal
variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
variable (W : WeierstrassCurve.Affine R)
local notation "V" => (W.map (algebraMap R K))
local notation "M" => WeierstrassCurve.Affine.FunctionField (W.map (algebraMap R K))
local notation "T" => pdAffineIntersection W
local notation "C" => pdInfinityRing W
local notation "J" => pdInfinityIntersection W
set_option maxHeartbeats 3200000
theorem transport_integral_full_range [Algebra R M] (tower : ∀ a : R, algebraMap K M (algebraMap R K a) = algebraMap R M a)
    (hy : traceGenericY V ≠ 0) :
    ∃ (i : W.CoordinateRing →ₐ[R] M) (g : C →ₐ[R] M) (f : T →ₐ[R] M),
      Function.Injective i ∧ Function.Injective g ∧ Function.Injective f ∧
      (∀ a, f (algebraMap W.CoordinateRing T a) = i a) ∧
      (∀ a, f (algebraMap C T a) = g a) ∧
      i (traceFrobX W) = traceGenericX V ∧ i (traceFrobY W) = traceGenericY V ∧
      g (traceFrobT W) = traceGenericX V / traceGenericY V ∧
      g (traceFrobZ W) = (traceGenericY V)⁻¹ ∧
      i.range = Algebra.adjoin R ({traceGenericX V,traceGenericY V} : Set M) ∧
      g.range = Algebra.adjoin R ({traceGenericX V / traceGenericY V,(traceGenericY V)⁻¹} : Set M) := by
  obtain ⟨i,hi,hx,hy',ri⟩ := transport_integral_affine_range (K := K) W tower
  exact transport_integral_full_range_aux W _ _ i hi hx hy' ri hy
#print axioms transport_integral_full_range
end Q484.Crystal
