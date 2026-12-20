import Q484.CrystalFull.TransportIntegralInjectRange
namespace Q484.Crystal
open Polynomial WeierstrassCurve.Affine
variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
variable (W : WeierstrassCurve.Affine R)
local notation "V" => (W.map (algebraMap R K))
local notation "M" => WeierstrassCurve.Affine.FunctionField (W.map (algebraMap R K))
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 120000
theorem transport_integral_affine_range [Algebra R M] [tower : IsScalarTower R K M] :
    ∃ i : W.CoordinateRing →ₐ[R] M, Function.Injective i ∧
      i (traceFrobX W) = traceGenericX V ∧ i (traceFrobY W) = traceGenericY V ∧
      i.range = Algebra.adjoin R ({traceGenericX V,traceGenericY V} : Set M) := by
  let j := CoordinateRing.map W (algebraMap R K)
  have hj (a : R) : j (algebraMap R W.CoordinateRing a) =
      algebraMap K (W.map (algebraMap R K)).CoordinateRing (algebraMap R K a) := by
    rw [IsScalarTower.algebraMap_apply R R[X] W.CoordinateRing,
      IsScalarTower.algebraMap_apply K K[X] (W.map (algebraMap R K)).CoordinateRing]
    have h := CoordinateRing.map_smul (W' := W) (algebraMap R K) (C a) 1
    rw [map_C, map_one, Algebra.smul_def, Algebra.smul_def, mul_one, mul_one] at h
    exact h
  let i : W.CoordinateRing →ₐ[R] M :=
    { (algebraMap (W.map (algebraMap R K)).CoordinateRing M).comp j with
      commutes' := fun a => by
        change algebraMap (W.map (algebraMap R K)).CoordinateRing M (j (algebraMap R W.CoordinateRing a)) = _
        rw [hj,← IsScalarTower.algebraMap_apply K (W.map (algebraMap R K)).CoordinateRing M,
          ← @IsScalarTower.algebraMap_apply R K M _ _ _ _ _ _ tower] }
  have hx : i (traceFrobX W) = traceGenericX V := by
    change algebraMap (W.map (algebraMap R K)).CoordinateRing M (j (CoordinateRing.mk W (C X))) =
      algebraMap (W.map (algebraMap R K)).CoordinateRing M (CoordinateRing.mk V (C X))
    unfold j
    rw [CoordinateRing.map_mk,map_C,map_X]
  have hy : i (traceFrobY W) = traceGenericY V := by
    change algebraMap (W.map (algebraMap R K)).CoordinateRing M (j (CoordinateRing.mk W X)) =
      algebraMap (W.map (algebraMap R K)).CoordinateRing M (CoordinateRing.mk V X)
    unfold j
    rw [CoordinateRing.map_mk,map_X]
  refine ⟨i,(IsFractionRing.injective (W.map (algebraMap R K)).CoordinateRing M).comp
    (CoordinateRing.map_injective (IsFractionRing.injective R K)),hx,hy,?_⟩
  rw [← hx,← hy]
  exact transport_integral_chart_range W.polynomial i
#print axioms transport_integral_affine_range
end Q484.Crystal





