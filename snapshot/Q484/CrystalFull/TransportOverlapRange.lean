import Q484.CrystalFull.TransportChartRange
import Q484.CrystalFull.TransportSubOpen

namespace Q484.Crystal
variable {k : Type*} [Field k] (W : WeierstrassCurve.Affine k)
set_option maxHeartbeats 2400000
local notation "T" => pdAffineIntersection W
local notation "C" => pdInfinityRing W
local notation "J" => pdInfinityIntersection W

theorem transport_overlap_range (hy : traceGenericY W ≠ 0)
    (f : T →ₐ[k] W.FunctionField)
    (he : ∀ a : W.CoordinateRing, f (algebraMap W.CoordinateRing T a) =
        algebraMap W.CoordinateRing W.FunctionField a) :
    let i := IsScalarTower.toAlgHom k W.CoordinateRing W.FunctionField
    let g := f.comp ((pdOverlapIso W).symm.toAlgHom.comp (IsScalarTower.toAlgHom k C J))
    g.range = Algebra.adjoin k
      ({traceGenericX W / traceGenericY W,(traceGenericY W)⁻¹} : Set W.FunctionField) ∧
    f.range = i.range ⊔ g.range := by
  intro i g
  have ht := congrArg f (pdOverlapIso_coordinates W).2.2.1
  have hz := congrArg f (pdOverlapIso_coordinates W).2.2.2
  rw [map_mul,pdLocY,he,map_one] at hz
  rw [map_mul,pdLocX,he] at ht
  change traceGenericY W * g (traceFrobZ W) = 1 at hz
  change g (traceFrobT W) = traceGenericX W * g (traceFrobZ W) at ht
  have e := eq_inv_of_mul_eq_one_right hz
  refine ⟨?_,le_antisymm ?_ (sup_le ?_ ?_)⟩
  · rw [div_eq_mul_inv,← e,← ht]
    exact transport_chart_range (pdInfinityPolynomial W) g
  · rintro _ ⟨a,rfl⟩
    let S := i.range ⊔ g.range
    have hi : i.range ≤ S := le_sup_left
    have hg : g.range ≤ S := le_sup_right
    obtain ⟨⟨p,s⟩,hs⟩ := IsLocalization.surj (Submonoid.powers (traceFrobY W)) a
    change a*algebraMap W.CoordinateRing T s.val = algebraMap W.CoordinateRing T p at hs
    obtain ⟨n,hn⟩ := s.property
    rw [← hn,map_pow] at hs
    have eq := congrArg f hs
    rw [map_mul,map_pow,he,he] at eq
    change f a * traceGenericY W ^ n = i p at eq
    have val : f a = i p * (g (traceFrobZ W))^n := by
      rw [← eq,mul_assoc,← mul_pow,hz,one_pow,mul_one]
    change f a ∈ S
    rw [val]
    exact S.mul_mem (hi ⟨p,rfl⟩) (S.pow_mem (hg ⟨_,rfl⟩) n)
  · rintro _ ⟨a,rfl⟩
    exact ⟨_,he a⟩
  · rintro _ ⟨a,rfl⟩
    exact ⟨_,rfl⟩

end Q484.Crystal
