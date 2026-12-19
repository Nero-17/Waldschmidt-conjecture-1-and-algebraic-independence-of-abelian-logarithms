import Q484.HeightFull.ChosenPsiModelClear
import Q484.HeightFull.ChosenManyPsiDouble

namespace Q484.Signed.Direct
open Q484.HeightDisk Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal NumberField
open PowerSeries
variable {I J F : Type} [NormedField F] [NumberField F] {K : PsiAxis I → Type}
set_option maxHeartbeats 1600000

theorem psiIntegralModelParams (E : WeierstrassCurve F) (W T : PowerSeries F)
    (h1 : IsIntegral ℤ E.a₁) (h2 : IsIntegral ℤ E.a₂) (h3 : IsIntegral ℤ E.a₃)
    (h4 : IsIntegral ℤ E.a₄) (h6 : IsIntegral ℤ E.a₆)
    (hw : LongWEquation E W) (hflow : derivative (X*T) = subst (X*T) (longField E W)) :
    IsIntegral ℤ (((24:ℕ):F)*(E.c₄/12/2)) ∧
    psiDoubleClear (integralClosure ℤ F).toSubring 24 3 (scalarSeries (longX W⁻¹ T E.b₂)) ∧
    constantCoeff (scalarSeries (longX W⁻¹ T E.b₂)) = 1 := by
  have two : IsIntegral ℤ (2:F) := by simpa using (isIntegral_natCast (R:=ℤ) (B:=F) 2)
  have four : IsIntegral ℤ (4:F) := by simpa using (isIntegral_natCast (R:=ℤ) (B:=F) 4)
  have n24 : IsIntegral ℤ (24:F) := by simpa using (isIntegral_natCast (R:=ℤ) (B:=F) 24)
  have hb : IsIntegral ℤ E.b₂ := (h1.pow 2).add (four.mul h2)
  have hc : IsIntegral ℤ E.c₄ := (hb.pow 2).sub (n24.mul ((two.mul h4).add (h1.mul h3)))
  obtain ⟨hwc,hv⟩ := psi_longW_mem (integralClosure ℤ F).toSubring E W h1 h2 h3 h4 h6 hw
  have hb' : ((12:ℕ):F) * (E.b₂/12) ∈ (integralClosure ℤ F).toSubring := by
    rw [show ((12:ℕ):F) * (E.b₂/12) = E.b₂ by push_cast; ring]
    exact hb
  obtain ⟨h0,hu⟩ := psiLongScalar_double 12 E W T hw hflow hwc hv hb'
  refine ⟨?_,hu,h0⟩
  rw [show ((24:ℕ):F) * (E.c₄/12/2) = E.c₄ by push_cast; ring]
  exact hc

theorem psiManyChartSeries_model_clear (E : I → WeierstrassCurve F) (W T : I → PowerSeries F)
    (h1 : ∀ i, IsIntegral ℤ (E i).a₁) (h2 : ∀ i, IsIntegral ℤ (E i).a₂)
    (h3 : ∀ i, IsIntegral ℤ (E i).a₃) (h4 : ∀ i, IsIntegral ℤ (E i).a₄)
    (h6 : ∀ i, IsIntegral ℤ (E i).a₆) (hw : ∀ i, LongWEquation (E i) (W i))
    (hflow : ∀ i, derivative (X*T i) = subst (X*T i) (longField (E i) (W i)))
    (n₀ : ℕ) (row col : J → I) (e : Sigma K ≃ J)
    {D : Ideal (𝓞 F)} {p : MvPolynomial (Unit × P K) F} (hp : gridIdealClear D p)
    {h cut : ℕ} (hh : h ≤ cut) (t : MarkParam I J →₀ ℕ) :
    gridIdealClear (D * Ideal.span {((24^cut * (2*cut).factorial^3 : ℕ) : 𝓞 F)})
      (chosenTotalCoeff (psiManyChartSeries (fun i => (E i).c₄/12) n₀ row col
        (fun i => scalarSeries (longX (W i)⁻¹ (T i) (E i).b₂)) e p) h t) := by
  have prm := fun i => psiIntegralModelParams (E i) (W i) (T i) (h1 i) (h2 i) (h3 i)
    (h4 i) (h6 i) (hw i) (hflow i)
  exact psiManyChartSeries_double _ n₀ row col _ e (b:=24) (d:=3)
    (fun i => (prm i).1) (by decide) (fun i => (prm i).2.1) (fun i => (prm i).2.2) hp hh t

#print axioms psiManyChartSeries_model_clear
end Q484.Signed.Direct
