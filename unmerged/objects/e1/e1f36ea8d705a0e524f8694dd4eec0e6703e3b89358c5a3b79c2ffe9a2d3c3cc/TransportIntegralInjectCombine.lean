import Q484.Crystal.TraceTransportActionOverlap
import Q484.CrystalFull.TransportIntegralInjectAway
import Q484.CrystalFull.TransportIntegralInjectRange
namespace Q484.Crystal
variable {R M : Type*} [CommRing R] [IsDomain R] [Field M] [Algebra R M]
variable (W : WeierstrassCurve.Affine R)
local notation "T" => pdAffineIntersection W
local notation "C" => pdInfinityRing W
local notation "J" => pdInfinityIntersection W
set_option maxHeartbeats 3200000
theorem transport_integral_full_range_aux (x y : M) (i : W.CoordinateRing →ₐ[R] M) (hi : Function.Injective i)
    (hx : i (traceFrobX W) = x) (hy' : i (traceFrobY W) = y)
    (ri : i.range = Algebra.adjoin R ({x,y} : Set M))
    (hy : y ≠ 0) :
    ∃ (i : W.CoordinateRing →ₐ[R] M) (g : C →ₐ[R] M) (f : T →ₐ[R] M),
      Function.Injective i ∧ Function.Injective g ∧ Function.Injective f ∧
      (∀ a, f (algebraMap W.CoordinateRing T a) = i a) ∧
      (∀ a, f (algebraMap C T a) = g a) ∧
      i (traceFrobX W) = x ∧ i (traceFrobY W) = y ∧
      g (traceFrobT W) = x / y ∧
      g (traceFrobZ W) = (y)⁻¹ ∧
      i.range = Algebra.adjoin R ({x,y} : Set M) ∧
      g.range = Algebra.adjoin R ({x / y,(y)⁻¹} : Set M) := by
  obtain ⟨f,hf,he⟩ := transport_integral_away i hi (traceFrobY W) (by rw [hy']; exact hy) T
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
#print axioms transport_integral_full_range_aux
end Q484.Crystal

