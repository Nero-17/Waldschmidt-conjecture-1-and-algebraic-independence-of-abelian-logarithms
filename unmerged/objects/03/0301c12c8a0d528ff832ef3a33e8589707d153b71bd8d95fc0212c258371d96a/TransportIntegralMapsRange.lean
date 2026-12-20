import Q484.CrystalFull.TransportIntegralInjectLocal
import Q484.CrystalFull.TransportIntegralMaps
namespace Q484.Crystal
universe u
variable {R A U L : Type u} [CommRing R] [CommRing A] [CommRing U] [Field L]
  [Algebra R A] [Algebra R U] [Algebra R L] [Algebra A U]
theorem transport_integral_maps_range (i : A →ₐ[R] L) (j : U →ₐ[R] L)
    (he : ∀ a, j (algebraMap A U a) = i a)
    (d : A) [IsLocalization.Away d U] (x : L) (hx : i d * x ∈ i.range) :
    x ∈ Set.range j := by
  obtain ⟨a,ha⟩ := hx
  change i a = i d * x at ha
  obtain ⟨v,hv⟩ := IsLocalization.Away.algebraMap_isUnit d (S:=U)
  refine ⟨↑v⁻¹ * algebraMap A U a,?_⟩
  rw [map_mul,he,ha,← he d,← hv,← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul]

variable {V J H : Type u} [CommRing V] [CommRing J] [CommRing H]
  [Algebra R V] [Algebra R J] [Algebra R H]
  [Algebra U H] [Algebra V H] [Algebra J H] [Algebra V J]
  [IsScalarTower R U H] [IsScalarTower R V H] [IsScalarTower R J H]
  [IsScalarTower V J H]
set_option maxHeartbeats 1800000
theorem transport_integral_maps_right (W : WeierstrassCurve.Affine R)
    [Algebra W.CoordinateRing J] [Algebra W.CoordinateRing H]
    [Algebra (pdInfinityRing W) J] [Algebra (pdInfinityRing W) V]
    [Algebra (pdAffineIntersection W) J]
    [IsScalarTower R (pdAffineIntersection W) J]
    [IsScalarTower W.CoordinateRing (pdAffineIntersection W) J]
    [IsScalarTower (pdInfinityRing W) (pdAffineIntersection W) J]
    [IsScalarTower (pdInfinityRing W) V J] [IsScalarTower W.CoordinateRing J H]
    (i : W.CoordinateRing →ₐ[R] L) (g : pdInfinityRing W →ₐ[R] L)
    (f : pdAffineIntersection W →ₐ[R] L)
    (ia : ∀ x, f (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = i x)
    (ib : ∀ x, f (algebraMap (pdInfinityRing W) (pdAffineIntersection W) x) = g x)
    (j : H →ₐ[R] L) (he : ∀ a, j (algebraMap W.CoordinateRing H a) = i a) :
    ∀ y, j (algebraMap V H (algebraMap (pdInfinityRing W) V y)) = g y := by
  let k := (j.comp (IsScalarTower.toAlgHom R J H)).comp
    (IsScalarTower.toAlgHom R (pdAffineIntersection W) J)
  have hk : k = f := by
    apply IsLocalization.algHom_ext (Submonoid.powers (traceFrobY W))
    apply AlgHom.ext
    intro x
    change j (algebraMap J H (algebraMap (pdAffineIntersection W) J
      (algebraMap W.CoordinateRing (pdAffineIntersection W) x))) =
      f (algebraMap W.CoordinateRing (pdAffineIntersection W) x)
    rw [← IsScalarTower.algebraMap_apply W.CoordinateRing (pdAffineIntersection W) J,
      ← IsScalarTower.algebraMap_apply W.CoordinateRing J H,he,ia]
  intro y
  rw [← ib,← hk]
  change _ = j (algebraMap J H (algebraMap (pdAffineIntersection W) J
    (algebraMap (pdInfinityRing W) (pdAffineIntersection W) y)))
  rw [← IsScalarTower.algebraMap_apply (pdInfinityRing W) (pdAffineIntersection W) J,
    IsScalarTower.algebraMap_apply (pdInfinityRing W) V J,
    ← IsScalarTower.algebraMap_apply V J H]
#print axioms transport_integral_maps_range
#print axioms transport_integral_maps_right
end Q484.Crystal
