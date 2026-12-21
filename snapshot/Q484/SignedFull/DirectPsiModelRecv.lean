import Q484.SignedFull.DirectPsiChartRecv
import Q484.HeightFull.ChosenPsiModelClear
import Q484.HeightFull.CommonFrame
import Q484.HeightDisk.ModelFrame

namespace Q484.Signed.Direct
open Q484.HeightDisk PowerSeries Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal
open Q484.Division Q484.Local NumberField IsDedekindDomain
open scoped NumberField
set_option maxHeartbeats 2800000
variable {F : Type} [NormedField F] [NumberField F]
    (E : WeierstrassCurve F) (W T : PowerSeries F)
    (h1 : IsIntegral ℤ E.a₁) (h2 : IsIntegral ℤ E.a₂) (h3 : IsIntegral ℤ E.a₃)
    (h4 : IsIntegral ℤ E.a₄) (h6 : IsIntegral ℤ E.a₆)
    (hw : LongWEquation E W) (hflow : derivative (X*T) = subst (X*T) (longField E W))
include h1 h2 h3 h4 h6 hw hflow

theorem psiModelUnitBound {L : Type} [NormedField L] [CharZero L] [IsUltrametricDist L]
    (q : ℕ) [Fact q.Prime] [NormedAlgebra ℚ_[q] L] (σ : F →+* L) :
    UnitBound ((q:ℝ)^3) (PowerSeries.map σ (scalarSeries (longX W⁻¹ T E.b₂))) := by
  have hm : LongWEquation (E.map σ) (PowerSeries.map σ W) := by
    unfold LongWEquation at hw ⊢
    simpa only [map_add,map_mul,map_pow,map_one,map_C,map_X] using! congrArg (PowerSeries.map σ) hw
  have hsub (A : PowerSeries F) : PowerSeries.map σ (subst (X*T) A) =
      subst (X * PowerSeries.map σ T) (PowerSeries.map σ A) := by
    rw [← longSeries_subst, ← longSeries_subst]
    ext n
    rw [coeff_map,longSeries,longSeries,coeff_mk,coeff_mk,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,← map_pow,coeff_map,coeff_map]
  have hfm : derivative (X * PowerSeries.map σ T) =
      subst (X * PowerSeries.map σ T) (longField (E.map σ) (PowerSeries.map σ W)) := by
    have h := congrArg (PowerSeries.map σ) hflow
    rw [series_derivative_map,hsub] at h
    simpa only [longField,map_sub,map_mul,map_pow,map_one,map_C,map_X,map_ofNat] using! h
  have hi (x : F) (hx : IsIntegral ℤ x) : ‖σ x‖ ≤ 1 :=
    integral_norm_le_one σ (⟨x,hx⟩ : 𝓞 F)
  obtain ⟨ha0,ha,ht,ha1,ht1,hb,_⟩ := modelCoefficients q (E.map σ)
    (PowerSeries.map σ W) (PowerSeries.map σ T) (hi _ h1) (hi _ h2) (hi _ h3)
    (hi _ h4) (hi _ h6) hm hfm
  rw [series_scalar_map,longX_map,series_inverse_map,← WeierstrassCurve.map_b₂]
  exact (longUnits q _ _ _ _ ha0 ha ht ha1 ht1 hb).2.2.2.2.2.2

theorem psiChartSeries_model_recv {I J : Type} {K : PsiAxis I → Type}
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (v : ↥(receivingPlaces F place))
    (n₀ : ℕ) (row col : J → I) (e : Sigma K ≃ J)
    {bits : ℕ} {p : MvPolynomial (Unit × P K) F}
    (hc : gridIdealClear (Ideal.span {((2:𝓞 F)^bits)}) p)
    (n : ℕ) (t : MarkParam I J →₀ ℕ) (m : ChosenGenerator I J →₀ ℕ) :
    ‖algebraMap F (receiveField F q place ((receivingIndex F place).symm v))
      ((chosenTotalCoeff (psiChartSeries (E.c₄/12) n₀ row col
        (scalarSeries (longX W⁻¹ T E.b₂)) e p) n t).coeff m)‖ ≤
      (2:ℝ)^bits * Real.exp ((Real.log 24 + 6*Real.log q)*n) := by
  have h := psiRowIntegralLocal q place v bits n 24 3 (by decide) _
    (psiChartSeries_model E W T h1 h2 h3 h4 h6 hw hflow n₀ row col e hc le_rfl t) m
  norm_num at h
  exact h

#print axioms psiModelUnitBound
#print axioms psiChartSeries_model_recv
end Q484.Signed.Direct
