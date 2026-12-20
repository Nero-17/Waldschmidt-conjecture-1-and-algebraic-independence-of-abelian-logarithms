import Q484.HeightFull.ChosenPsiModelClear
import Q484.SignedFull.DirectPsiChartDegree
import Q484.SignedFull.DirectPsiChartUniform
namespace Q484.Signed.Direct
open Q484.HeightDisk Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal Q484.Smooth
open PowerSeries NumberField
set_option maxHeartbeats 1800000

theorem psiChartSeries_priced (E : WeierstrassCurve ℚ) (W T : PowerSeries ℚ)
    (h1 : IsIntegral ℤ E.a₁) (h2 : IsIntegral ℤ E.a₂) (h3 : IsIntegral ℤ E.a₃)
    (h4 : IsIntegral ℤ E.a₄) (h6 : IsIntegral ℤ E.a₆)
    (hw : LongWEquation E W) (hflow : derivative (X*T) = subst (X*T) (longField E W))
    (n₀ : ℕ) :
    let u := scalarSeries (longX W⁻¹ T E.b₂)
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ {F I J : Type} [Field F] [NumberField F] {K : PsiAxis I → Type}
      (row col : J → I) (e : Sigma K ≃ J) (p : MvPolynomial (Unit × P K) F)
      (D : Ideal (𝓞 F)), D ≠ ⊥ → gridIdealClear D p → ∀ cut : ℕ,
      let den := D * Ideal.span {((24^cut * (2*cut).factorial^3 : ℕ) : 𝓞 F)}
      let z := psiChartSeries (algebraMap ℚ F (E.c₄/12)) n₀ row col
        (PowerSeries.map (algebraMap ℚ F) u) e p
      den ≠ ⊥ ∧ normalizedLogNorm den = normalizedLogNorm D +
        ((cut:ℝ) * Real.log 24 + 3 * Real.log ((2*cut).factorial:ℝ)) ∧
      ∀ h ≤ cut, ∀ t : MarkParam I J →₀ ℕ,
        let q := chosenTotalCoeff z h t
        gridIdealClear den q ∧ q.totalDegree ≤ 2*h+p.totalDegree ∧
        ∀ φ : F →+* ℂ, simplexMass (MvPolynomial.map φ q) ≤
          simplexMass (MvPolynomial.map φ p) * 2^p.totalDegree * C₀^h := by
  intro u
  obtain ⟨C₀,hC,mass⟩ := psiChartSeries_uniform E W T hw hflow n₀
  refine ⟨C₀,hC,?_⟩
  intro F I J _ _ K row col e p D hD hp cut den z
  obtain ⟨hne,hprice⟩ := psiResult_double_cost hD (b:=24) (by decide) 3 cut
  refine ⟨hne,by simpa [den] using hprice,?_⟩
  intro h hh t q
  refine ⟨?_,psiChartSeries_degree _ _ _ _ _ _ p h t,fun φ => mass φ row col e p h t⟩
  have two : IsIntegral ℤ (2:ℚ) := by simpa using (isIntegral_natCast (R:=ℤ) (B:=ℚ) 2)
  have four : IsIntegral ℤ (4:ℚ) := by simpa using (isIntegral_natCast (R:=ℤ) (B:=ℚ) 4)
  have n24 : IsIntegral ℤ (24:ℚ) := by simpa using (isIntegral_natCast (R:=ℤ) (B:=ℚ) 24)
  have hb : IsIntegral ℤ E.b₂ := (h1.pow 2).add (four.mul h2)
  have hc : IsIntegral ℤ E.c₄ := (hb.pow 2).sub (n24.mul ((two.mul h4).add (h1.mul h3)))
  obtain ⟨hwc,hv⟩ := psi_longW_mem (integralClosure ℤ ℚ).toSubring E W h1 h2 h3 h4 h6 hw
  have hb' : ((12:ℕ):ℚ) * (E.b₂/12) ∈ (integralClosure ℤ ℚ).toSubring := by
    rw [show ((12:ℕ):ℚ) * (E.b₂/12) = E.b₂ by push_cast; ring]
    exact hb
  obtain ⟨h0,hu⟩ := psiLongScalar_double 12 E W T hw hflow hwc hv hb'
  have h0' : constantCoeff (PowerSeries.map (algebraMap ℚ F) u) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, coeff_zero_eq_constantCoeff_apply,show constantCoeff u = 1 from h0,map_one]
  refine psiChartSeries_double _ _ _ _ _ e (b:=24) (d:=3) ?_ (by decide) ?_ h0' hp hh t
  · have hg : IsIntegral ℤ ((24:ℚ)*(E.c₄/12/2)) := by
      rw [show (24:ℚ)*(E.c₄/12/2) = E.c₄ by ring]
      exact hc
    have hm : IsIntegral ℤ (algebraMap ℚ F ((24:ℚ)*(E.c₄/12/2))) :=
      IsIntegral.map (algebraMap ℚ F).toIntAlgHom hg
    rw [map_mul,map_ofNat,map_div₀ _ _ (2:ℚ),map_ofNat] at hm
    simpa only [Nat.cast_ofNat] using hm
  · intro n
    have hm : IsIntegral ℤ (algebraMap ℚ F
        (((24:ℕ):ℚ)^n * ((2*n).factorial:ℚ)^3 * coeff n u)) :=
      IsIntegral.map (algebraMap ℚ F).toIntAlgHom (hu n)
    rw [PowerSeries.coeff_map]
    simp only [map_mul,map_pow,map_natCast] at hm
    exact hm
#print axioms psiChartSeries_priced
end Q484.Signed.Direct
