import Q484.CrystalFull.TransportIntegralMapsRead
namespace Q484.Crystal.NeroFirstCopy
variable {R K : Type} [CommRing R] [Field K] [Algebra R K]
variable (W : WeierstrassCurve.Affine R)
local notation "M" => WeierstrassCurve.Affine.FunctionField (W.map (algebraMap R K))
theorem firstDeuringSourceCoordinatesN7
    {U : Type} [CommRing U] [Algebra R U] [Algebra W.CoordinateRing U]
    (j : U →ₐ[R] M)
    (hj : ∀ x, j (algebraMap W.CoordinateRing U x) =
      algebraMap (W.map (algebraMap R K)).CoordinateRing M
        ((traceCurveExtension W K).affine x)) :
    j (algebraMap W.CoordinateRing U (traceFrobX W)) =
      traceGenericX (W.map (algebraMap R K)) ∧
    j (algebraMap W.CoordinateRing U (traceFrobY W)) =
      traceGenericY (W.map (algebraMap R K)) := by
  constructor
  · rw [hj, (traceCurveExtension W K).x] <;> rfl
  · rw [hj, (traceCurveExtension W K).y] <;> rfl
#print axioms firstDeuringSourceCoordinatesN7
end Q484.Crystal.NeroFirstCopy
