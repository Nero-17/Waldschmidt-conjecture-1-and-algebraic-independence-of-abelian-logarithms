import Q484.CrystalFull.TransportInfinityInject
import Q484.Crystal.TraceTransportFrobBasis
import Q484.Crystal.PDOverlapIso
import Q484.Crystal.TraceAtlas

namespace Q484.Crystal
variable {k : Type*} [Field k] (W : WeierstrassCurve.Affine k)
set_option maxHeartbeats 2000000
local notation "T" => pdAffineIntersection W
local notation "C" => pdInfinityRing W
local notation "J" => pdInfinityIntersection W

theorem transport_overlap_embedding (hy : traceGenericY W ≠ 0) :
    ∃ f : T →ₐ[k] W.FunctionField, Function.Injective f ∧
      ∀ a : W.CoordinateRing, f (algebraMap W.CoordinateRing T a) =
        algebraMap W.CoordinateRing W.FunctionField a := by
  let i := IsScalarTower.toAlgHom k W.CoordinateRing W.FunctionField
  have u : IsUnit (i (traceFrobY W)) := isUnit_iff_ne_zero.mpr hy
  let f : T →ₐ[k] W.FunctionField := IsLocalization.Away.liftAlgHom _ u
  have he (a : W.CoordinateRing) : f (algebraMap W.CoordinateRing T a) =
      algebraMap W.CoordinateRing W.FunctionField a := by simp [f,i]
  refine ⟨f,?_,he⟩
  intro a b hab
  obtain ⟨⟨p,s⟩,hs⟩ := IsLocalization.surj (Submonoid.powers (traceFrobY W)) (a-b)
  change (a-b)*algebraMap W.CoordinateRing T s.val = algebraMap W.CoordinateRing T p at hs
  have e := congrArg f hs
  rw [map_mul,map_sub,hab,sub_self,zero_mul,he] at e
  have z : p = 0 := IsFractionRing.injective W.CoordinateRing W.FunctionField
    (e.symm.trans (map_zero _).symm)
  rw [z,map_zero] at hs
  exact sub_eq_zero.mp ((IsLocalization.map_units T s).mul_right_cancel
    (hs.trans (zero_mul _).symm))

theorem transport_infinity_embedding (hy : traceGenericY W ≠ 0) :
    ∃ g : C →ₐ[k] W.FunctionField, Function.Injective g ∧
      g (traceFrobT W) = traceGenericX W / traceGenericY W ∧
      g (traceFrobZ W) = (traceGenericY W)⁻¹ := by
  obtain ⟨f,hf,he⟩ := transport_overlap_embedding W hy
  let j := IsScalarTower.toAlgHom k C J
  let g := f.comp ((pdOverlapIso W).symm.toAlgHom.comp j)
  have inj : Function.Injective j := transport_infinity_injective W J
  have ht := congrArg f (pdOverlapIso_coordinates W).2.2.1
  have hz := congrArg f (pdOverlapIso_coordinates W).2.2.2
  rw [map_mul,pdLocY,he,map_one] at hz
  rw [map_mul,pdLocX,he] at ht
  change traceGenericY W * g (traceFrobZ W) = 1 at hz
  change g (traceFrobT W) = traceGenericX W * g (traceFrobZ W) at ht
  have e := eq_inv_of_mul_eq_one_right hz
  exact ⟨g,hf.comp ((pdOverlapIso W).symm.injective.comp inj),
    by rw [ht,e,div_eq_mul_inv],e⟩

end Q484.Crystal
