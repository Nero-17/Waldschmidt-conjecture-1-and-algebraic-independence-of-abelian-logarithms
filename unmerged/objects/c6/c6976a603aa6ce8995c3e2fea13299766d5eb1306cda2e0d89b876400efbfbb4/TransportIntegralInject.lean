import Q484.CrystalFull.TransportIntegralInjectAway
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
theorem transport_integral_full_range [Algebra R M] [IsScalarTower R K M]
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
  obtain ⟨i,hi,hx,hy',ri⟩ := transport_integral_affine_range (K := K) W
  obtain ⟨f,hf,he⟩ := transport_integral_away i hi (traceFrobY W) (hy' ▸ hy) T
  let j := IsScalarTower.toAlgHom R C J
  let g := f.comp ((pdOverlapIso W).symm.toAlgHom.comp j)
  have inj : Function.Injective j := transport_integral_infinity_injective W J
  have ht := congrArg f (pdOverlapIso_coordinates W).2.2.1
  have hz := congrArg f (pdOverlapIso_coordinates W).2.2.2
  rw [map_mul,pdLocY,he,map_one] at hz
  rw [map_mul,pdLocX,he] at ht
  change i (traceFrobY W) * g (traceFrobZ W) = 1 at hz
  change g (traceFrobT W) = i (traceFrobX W) * g (traceFrobZ W) at ht
  rw [hy'] at hz
  have e := eq_inv_of_mul_eq_one_right hz
  rw [hx,e,← div_eq_mul_inv] at ht
  refine ⟨i,g,f,hi,hf.comp ((pdOverlapIso W).symm.injective.comp inj),hf,he,
    fun _ => rfl,hx,hy',ht,e,ri,?_⟩
  rw [← ht,← e]
  exact transport_integral_chart_range (pdInfinityPolynomial W) g
#print axioms transport_integral_full_range
end Q484.Crystal


