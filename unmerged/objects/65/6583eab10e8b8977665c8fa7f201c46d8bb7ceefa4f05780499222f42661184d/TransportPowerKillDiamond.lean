import Q484.CrystalFull.TransportPlaneBase
import Q484.CrystalFull.TransportPlanePolynomial
namespace Q484.Crystal
open MvPolynomial
universe u
variable {O R k K : Type u} [CommRing O] [CommRing R] [CommRing k] [CommRing K]
  [Algebra O R] [Algebra O k] [Algebra k K] [Algebra R K]
set_option maxHeartbeats 3000000
private theorem reference_heq {α : Type*} {β : α → Type*} (f : ∀ x, β x) {x y : α} (e : x = y) : f x ≍ f y := by subst y; rfl
theorem transport_reference_diamond (W : WeierstrassCurve.Affine O)
    (comm : ∀ z, algebraMap k K (algebraMap O k z) = algebraMap R K (algebraMap O R z)) :
    (W.map (algebraMap O k)).map (algebraMap k K) =
      (W.map (algebraMap O R)).map (algebraMap R K) ∧
    (∀ z : W.CoordinateRing, (traceCurveExtension (W.map (algebraMap O k)) K).affine ((traceCurveExtension W k).affine z) ≍
      (traceCurveExtension (W.map (algebraMap O R)) K).affine ((traceCurveExtension W R).affine z)) ∧
    (∀ z : pdInfinityRing W, (traceCurveExtension (W.map (algebraMap O k)) K).infinity ((traceCurveExtension W k).infinity z) ≍
      (traceCurveExtension (W.map (algebraMap O R)) K).infinity ((traceCurveExtension W R).infinity z)) := by
  have eq : (W.map (algebraMap O k)).map (algebraMap k K) =
      (W.map (algebraMap O R)).map (algebraMap R K) := by
    simp [WeierstrassCurve.Affine.map,WeierstrassCurve.map,comm]
  have e : (algebraMap k K).comp (algebraMap O k) =
      (algebraMap R K).comp (algebraMap O R) := RingHom.ext comm
  refine ⟨eq,?_,?_⟩
  · intro z
    obtain ⟨P,rfl⟩ := transport_plane_affine W z
    rw [transport_plane_affine_base,transport_plane_affine_base,
      transport_plane_affine_base,transport_plane_affine_base,
      map_map,map_map,e]
    exact reference_heq (fun W : WeierstrassCurve.Affine K =>
      eval₂ (algebraMap K W.CoordinateRing) ![traceFrobX W,traceFrobY W]
        (map ((algebraMap R K).comp (algebraMap O R)) P)) eq
  · intro z
    obtain ⟨P,rfl⟩ := transport_plane_infinity W z
    rw [transport_plane_infinity_base,transport_plane_infinity_base,
      transport_plane_infinity_base,transport_plane_infinity_base,
      map_map,map_map,e]
    exact reference_heq (fun W : WeierstrassCurve.Affine K =>
      eval₂ (algebraMap K (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W]
        (map ((algebraMap R K).comp (algebraMap O R)) P)) eq
#print axioms transport_reference_diamond
end Q484.Crystal
