import Q484.HeightFull.ChosenPsiLongScalar
import Q484.HeightFull.ChosenPsiLongW
namespace Q484.Signed.Direct
open Q484.HeightDisk Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal NumberField
open PowerSeries
variable {I J F : Type} [NormedField F] [NumberField F] {K : PsiAxis I → Type}
set_option maxHeartbeats 1600000

theorem psiChartSeries_model (E : WeierstrassCurve F) (W T : PowerSeries F)
    (h1 : IsIntegral ℤ E.a₁) (h2 : IsIntegral ℤ E.a₂) (h3 : IsIntegral ℤ E.a₃)
    (h4 : IsIntegral ℤ E.a₄) (h6 : IsIntegral ℤ E.a₆)
    (hw : LongWEquation E W) (hflow : derivative (X*T) = subst (X*T) (longField E W))
    (n₀ : ℕ) (row col : J → I) (e : Sigma K ≃ J)
    {D : Ideal (𝓞 F)} {p : MvPolynomial (Unit × P K) F} (hp : gridIdealClear D p)
    {h cut : ℕ} (hh : h ≤ cut) (t : MarkParam I J →₀ ℕ) :
    gridIdealClear (D * Ideal.span {((24^cut * (2*cut).factorial^3 : ℕ) : 𝓞 F)})
      (chosenTotalCoeff (psiChartSeries (E.c₄/12) n₀ row col
        (scalarSeries (longX W⁻¹ T E.b₂)) e p) h t) := by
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
  refine psiChartSeries_double _ n₀ row col _ e (b:=24) (d:=3) ?_ (by decide) hu h0 hp hh t
  rw [show ((24:ℕ):F) * (E.c₄/12/2) = E.c₄ by push_cast; ring]
  exact hc

#print axioms psiChartSeries_model
end Q484.Signed.Direct
