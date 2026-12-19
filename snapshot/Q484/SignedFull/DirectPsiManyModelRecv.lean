import Q484.SignedFull.DirectPsiChartRecv
import Q484.SignedFull.DirectPsiManyModelClear
import Q484.HeightFull.ChosenManyPsiModel
import Q484.HeightFull.ChosenManyPsiDouble
namespace Q484.Signed.Direct
open Q484.HeightDisk PowerSeries Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal
open Q484.Division Q484.Local NumberField IsDedekindDomain
open scoped NumberField
variable {I J : Type} {K : PsiAxis I → Type}
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency true

theorem psiManyChartSeries_model_recv {F : Type} [NormedField F] [NumberField F]
    (E : I → WeierstrassCurve F) (W T : I → PowerSeries F)
    (h1 : ∀ i, IsIntegral ℤ (E i).a₁) (h2 : ∀ i, IsIntegral ℤ (E i).a₂)
    (h3 : ∀ i, IsIntegral ℤ (E i).a₃) (h4 : ∀ i, IsIntegral ℤ (E i).a₄)
    (h6 : ∀ i, IsIntegral ℤ (E i).a₆) (hw : ∀ i, LongWEquation (E i) (W i))
    (hflow : ∀ i, derivative (X*T i) = subst (X*T i) (longField (E i) (W i)))
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (v : ↥(receivingPlaces F place))
    (n₀ : ℕ) (row col : J → I) (e : Sigma K ≃ J)
    {bits : ℕ} {p : MvPolynomial (Unit × P K) F}
    (hc : gridIdealClear (Ideal.span {((2:𝓞 F)^bits)}) p)
    (n : ℕ) (t : MarkParam I J →₀ ℕ) (m : ChosenGenerator I J →₀ ℕ) :
    ‖algebraMap F (receiveField F q place ((receivingIndex F place).symm v))
      ((chosenTotalCoeff (psiManyChartSeries (fun i => ((E i).c₄/12)) n₀ row col
        (fun i => (scalarSeries (longX (W i)⁻¹ (T i) (E i).b₂))) e p) n t).coeff m)‖ ≤
      (2:ℝ)^bits * Real.exp ((Real.log 24 + 6*Real.log q)*n) := by
  have h := psiRowIntegralLocal q place v bits n 24 3 (by decide) _
    (psiManyChartSeries_model_clear E W T h1 h2 h3 h4 h6 hw hflow n₀ row col e hc le_rfl t) m
  simpa only [Nat.cast_ofNat, show (2:ℝ)*3 = 6 by norm_num] using h

theorem psiManyChartSeries_rat_recv {F : Type} [Field F] [NumberField F]
    (E : I → WeierstrassCurve ℚ) (W T : I → PowerSeries ℚ)
    (h1 : ∀ i, IsIntegral ℤ (E i).a₁) (h2 : ∀ i, IsIntegral ℤ (E i).a₂)
    (h3 : ∀ i, IsIntegral ℤ (E i).a₃) (h4 : ∀ i, IsIntegral ℤ (E i).a₄)
    (h6 : ∀ i, IsIntegral ℤ (E i).a₆) (hw : ∀ i, LongWEquation (E i) (W i))
    (hflow : ∀ i, derivative (X*T i) = subst (X*T i) (longField (E i) (W i)))
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (v : ↥(receivingPlaces F place))
    (n₀ : ℕ) (row col : J → I) (e : Sigma K ≃ J)
    {bits : ℕ} {p : MvPolynomial (Unit × P K) F}
    (hc : gridIdealClear (Ideal.span {((2:𝓞 F)^bits)}) p)
    (n : ℕ) (t : MarkParam I J →₀ ℕ) (m : ChosenGenerator I J →₀ ℕ) :
    ‖algebraMap F (receiveField F q place ((receivingIndex F place).symm v))
      ((chosenTotalCoeff (psiManyChartSeries (fun i => algebraMap ℚ F ((E i).c₄/12)) n₀ row col
        (fun i => PowerSeries.map (algebraMap ℚ F) (scalarSeries (longX (W i)⁻¹ (T i) (E i).b₂))) e p) n t).coeff m)‖ ≤
      (2:ℝ)^bits * Real.exp ((Real.log 24 + 6*Real.log q)*n) := by
  have prm := fun j => psiModelClearParams (E j) (W j) (T j) (h1 j) (h2 j) (h3 j)
    (h4 j) (h6 j) (hw j) (hflow j) F
  have h := psiRowIntegralLocal q place v bits n 24 3 (by decide) _
    (psiManyChartSeries_double (fun i => algebraMap ℚ F ((E i).c₄/12)) n₀ row col
      (fun i => PowerSeries.map (algebraMap ℚ F) (scalarSeries (longX (W i)⁻¹ (T i) (E i).b₂)))
      e (b:=24) (d:=3) (fun j => (prm j).1) (by decide) (fun j => (prm j).2.1)
      (fun j => (prm j).2.2) hc le_rfl t) m
  simpa only [Nat.cast_ofNat, show (2:ℝ)*3 = 6 by norm_num] using h

#print axioms psiManyChartSeries_model_recv
#print axioms psiManyChartSeries_rat_recv
end Q484.Signed.Direct
