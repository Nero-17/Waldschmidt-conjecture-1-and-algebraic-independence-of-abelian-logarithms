import Q484.CrystalFull.TransportLiftSquareHenselAway
namespace Q484.Crystal
universe u
variable {R K U V : Type u} [CommRing R] [CommRing K] [CommRing U] [CommRing V]
  [Algebra R K] [Algebra R U] [Algebra R V]
set_option maxHeartbeats 900000

theorem transport_hensel_away_affine (W : WeierstrassCurve.Affine R)
    (sur : Function.Surjective (algebraMap R K))
    (nil : ∀ z, algebraMap R K z = 0 → IsNilpotent z)
    [Algebra W.CoordinateRing U] [Algebra (W.map (algebraMap R K)).CoordinateRing V]
    [IsScalarTower R W.CoordinateRing U] [IsScalarTower R (W.map (algebraMap R K)).CoordinateRing V]
    (d : W.CoordinateRing) (e : (W.map (algebraMap R K)).CoordinateRing) (he : (traceCurveExtension W K).affine d = e)
    [IsLocalization.Away d U] [IsLocalization.Away e V] :
    ∃ a : U →ₐ[R] V, Function.Surjective a ∧ (∀ z, a z = 0 → IsNilpotent z) ∧
      ∀ z, a (algebraMap W.CoordinateRing U z) =
        algebraMap (W.map (algebraMap R K)).CoordinateRing V ((traceCurveExtension W K).affine z) := by
  obtain ⟨s,n⟩ := (transport_curve_nil sur nil W (traceCurveExtension W K)).1
  exact transport_hensel_away (traceCurveExtension W K).affine s n d e he
#print axioms transport_hensel_away_affine

theorem transport_hensel_away_infinity (W : WeierstrassCurve.Affine R)
    (sur : Function.Surjective (algebraMap R K))
    (nil : ∀ z, algebraMap R K z = 0 → IsNilpotent z)
    [Algebra (pdInfinityRing W) U] [Algebra (pdInfinityRing (W.map (algebraMap R K))) V]
    [IsScalarTower R (pdInfinityRing W) U] [IsScalarTower R (pdInfinityRing (W.map (algebraMap R K))) V]
    (d : (pdInfinityRing W)) (e : (pdInfinityRing (W.map (algebraMap R K)))) (he : (traceCurveExtension W K).infinity d = e)
    [IsLocalization.Away d U] [IsLocalization.Away e V] :
    ∃ a : U →ₐ[R] V, Function.Surjective a ∧ (∀ z, a z = 0 → IsNilpotent z) ∧
      ∀ z, a (algebraMap (pdInfinityRing W) U z) =
        algebraMap (pdInfinityRing (W.map (algebraMap R K))) V ((traceCurveExtension W K).infinity z) := by
  obtain ⟨s,n⟩ := (transport_curve_nil sur nil W (traceCurveExtension W K)).2
  exact transport_hensel_away (traceCurveExtension W K).infinity s n d e he
#print axioms transport_hensel_away_infinity

end Q484.Crystal
