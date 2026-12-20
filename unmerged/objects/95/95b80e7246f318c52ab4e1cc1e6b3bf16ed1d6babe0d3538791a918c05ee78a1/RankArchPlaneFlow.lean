import Q484.HeightFull.CommonFrame
import Q484.HeightDisk.ModelFrame
namespace Q484.Height
open Q484.HeightDisk PowerSeries
set_option maxHeartbeats 1800000

theorem rankArchPlaneFlowMap {K L : Type} [NormedField K] [NormedField L]
    [CharZero K] [CharZero L] (E : WeierstrassCurve K) (f : K →+* L)
    (W T : PowerSeries K) (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W)) :
    LongWEquation (E.map f) (PowerSeries.map f W) ∧
    derivative (X * PowerSeries.map f T) =
      PowerSeries.subst (X * PowerSeries.map f T) (longField (E.map f) (PowerSeries.map f W)) := by
  constructor
  · unfold LongWEquation at hw ⊢
    simpa only [map_add,map_mul,map_pow,map_one,map_C,map_X] using! congrArg (PowerSeries.map f) hw
  have hsub (A : PowerSeries K) : PowerSeries.map f (PowerSeries.subst (X*T) A) =
      PowerSeries.subst (X * PowerSeries.map f T) (PowerSeries.map f A) := by
    rw [← longSeries_subst, ← longSeries_subst]
    ext n
    rw [coeff_map,longSeries,longSeries,coeff_mk,coeff_mk,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,← map_pow,coeff_map,coeff_map]
  have h := congrArg (PowerSeries.map f) hflow
  rw [series_derivative_map,hsub] at h
  simpa only [longField,map_sub,map_mul,map_pow,map_one,map_C,map_X,map_ofNat] using! h

theorem rankArchPlaneFlow {F K L : Type} [Field F] [NormedField K] [NormedField L]
    [CharZero K] [CharZero L] [IsUltrametricDist L] (D : WeierstrassCurve.Affine ℤ)
    (σ : F →+* L) (f : K →+* L) (W T : PowerSeries K)
    (hw : LongWEquation (WeierstrassCurve.map D (Int.castRingHom K)) W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T)
      (longField (WeierstrassCurve.map D (Int.castRingHom K)) W)) :
    let M₀ := WeierstrassCurve.map D (Int.castRingHom F)
    ‖(M₀.map σ).a₁‖ ≤ 1 ∧ ‖(M₀.map σ).a₂‖ ≤ 1 ∧ ‖(M₀.map σ).a₃‖ ≤ 1 ∧
    ‖(M₀.map σ).a₄‖ ≤ 1 ∧ ‖(M₀.map σ).a₆‖ ≤ 1 ∧
    LongWEquation (M₀.map σ) (PowerSeries.map f W) ∧
    derivative (X * PowerSeries.map f T) = PowerSeries.subst (X * PowerSeries.map f T)
      (longField (M₀.map σ) (PowerSeries.map f W)) := by
  intro M₀
  have bound (a : ℤ) : ‖σ (Int.castRingHom F a)‖ ≤ 1 := by
    rw [Int.coe_castRingHom,map_intCast]
    exact IsUltrametricDist.norm_intCast_le_one L a
  refine ⟨bound D.a₁,bound D.a₂,bound D.a₃,bound D.a₄,bound D.a₆,?_⟩
  have eq : M₀.map σ = (WeierstrassCurve.map D (Int.castRingHom K)).map f := by
    simp only [M₀,WeierstrassCurve.map,Int.coe_castRingHom,map_intCast]
  rw [eq]
  exact rankArchPlaneFlowMap _ f W T hw hflow

#print axioms rankArchPlaneFlowMap
#print axioms rankArchPlaneFlow
end Q484.Height
