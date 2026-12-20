import Q484.HeightFull.ChosenPsiDyadicMass
import Q484.HeightFull.ChosenPsiStageFee
import Q484.HeightFull.ChosenPsiFamilyIdeal
import Q484.HeightFull.ChosenStageMass
import Q484.Scales.Absorption
namespace Q484.Signed.Direct
open Q484.HeightDisk Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal Q484.Smooth
open Q484.Height Q484.Scales Filter PowerSeries NumberField
set_option maxHeartbeats 2100000
variable {I : Type} [Fintype I] {seq Δ : ℕ → ℕ}

theorem psiDyadicStage (E : WeierstrassCurve ℚ) (W T : PowerSeries ℚ)
    (h1 : IsIntegral ℤ E.a₁) (h2 : IsIntegral ℤ E.a₂) (h3 : IsIntegral ℤ E.a₃)
    (h4 : IsIntegral ℤ E.a₄) (h6 : IsIntegral ℤ E.a₆)
    (hw : LongWEquation E W) (hflow : derivative (PowerSeries.X*T) = subst (PowerSeries.X*T) (longField E W))
    (n₀ : ℕ) (scale : PaperScale seq Δ) {α C₁ : ℝ} (hα : 0 ≤ α) (hc : 1 ≤ C₁)
    (b : ℕ) (K : PsiAxis I → Type) [∀ i, Fintype (K i)] :
    let u := scalarSeries (longX W⁻¹ T E.b₂)
    ∀ᶠ i in atTop,
    let m := seq i
    let R := smoothR m
    let A := precision α m (Δ i)
    let cut := ⌈C₁*A⌉₊
    ∀ {F ι : Type} [Field F] [NumberField F] (ρ : F →+* ℂ) (ii : F), ρ ii = Complex.I →
    ∀ (p : ι → MvPolynomial (Unit × P K) F) (D bits : ℕ) (G : ℝ),
    0 ≤ G → (∀ a, (p a).totalDegree ≤ D) →
    (∀ a j, ∃ x y : ℤ, (2:F)^bits * (p a).coeff j = (x:F)+(y:F)*ii) →
    (∀ (ψ : F →+* ℂ) a j, ‖ψ ((p a).coeff j)‖ ≤ Real.exp G) →
    (D:ℝ) ≤ (m:ℝ)*R^(b+7) → G+bits*Real.log 2 ≤ (m:ℝ)*R^(b+7) →
    let den := Ideal.span {((2:𝓞 F)^bits)} * Ideal.span {((24^cut*(2*cut).factorial^3:ℕ):𝓞 F)}
    (cut:ℝ) ≤ A*R^2 ∧ den ≠ ⊥ ∧ normalizedLogNorm den ≤ A*R^(b+8) ∧
    ∀ {J : Type} (row col : J → I) (e : Sigma K ≃ J) (a : ι) (h : ℕ), h ≤ cut →
      ∀ t : MarkParam I J →₀ ℕ,
      let q := chosenTotalCoeff (psiChartSeries (algebraMap ℚ F (E.c₄/12)) n₀ row col
        (PowerSeries.map (algebraMap ℚ F) u) e (p a)) h t
      gridIdealClear den q ∧ (q.totalDegree:ℝ) ≤ A*R^(b+8) ∧
      ∀ φ : F →+* ℂ, simplexMass (MvPolynomial.map φ q) ≤ Real.exp (A*R^(b+14)) := by
  intro u
  obtain ⟨C,hC,priced⟩ := psiChartFamily_priced E W T h1 h2 h3 h4 h6 hw hflow n₀
  filter_upwards [scale.m_top.eventually (chosenPsiDyadicMass (Unit × P K) b),
    scale.m_top.eventually (psiStageCutPrice C₁ hc (b+10) b),
    scale.m_top.eventually (chosenStageMass 1 0 (b+10)),
    scale.precision_square α ((b+10:ℕ):ℝ),scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1),
    (tendsto_natCast_atTop_atTop.comp scale.m_top).eventually (eventually_ge_atTop C)]
    with i mass fee stage hs hd hr hm
  intro m R A cut F ι _ _ ρ ii hi p D bits G hg hdeg hdy ha hD hG den
  have hP : (m:ℝ) ≤ A := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow (Nat.one_le_cast.mpr hd) (show 0 ≤ 2*α by positivity))
  have hsize : A*R^(b+10) ≤ (m:ℝ)^2 := by simpa only [Real.rpow_natCast] using hs
  have hR : 1 ≤ R := hr
  have hmC : C ≤ (m:ℝ) := hm
  obtain ⟨hk,hdeg',hfee⟩ := fee hP hsize hg hD hG
  have clear := psiFamily_dyadic_clear ρ ii hi bits p hdy
  obtain ⟨hne,hlog,_⟩ := psiFamilyIdeal p bits clear
  obtain ⟨hn,hl⟩ := psiResult_double_cost hne (b:=24) (by decide) 3 cut
  rw [hlog] at hl
  refine ⟨hk,hn,hl.le.trans (by simpa only [Nat.cast_ofNat] using hfee),?_⟩
  intro J row col e a h hh t q
  obtain ⟨hclear,hqd,hqm⟩ := (priced row col e p bits clear cut).2.2 a h hh t
  refine ⟨hclear,le_trans (Nat.cast_le.mpr (hqd.trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ hh) (hdeg a)))) hdeg',?_⟩
  intro φ
  have hmass := mass (p a) (hdeg a) (fun ψ => ha ψ a) hD hG φ
  have hbound : (m:ℝ)*R^(b+10) ≤ A*R^(b+10) :=
    mul_le_mul_of_nonneg_right hP (by positivity)
  have hdc : ((p a).totalDegree:ℝ) ≤ A*R^(b+10) := (Nat.cast_le.mpr (hdeg a)).trans
    (hD.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by omega : b+7 ≤ b+10))
      (Nat.cast_nonneg m)).trans hbound))
  have hhc : (h:ℝ) ≤ A*R^(b+10) := (Nat.cast_le.mpr hh).trans (hk.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by omega)) ((Nat.cast_nonneg _).trans hP)))
  have hh' := stage (cut:=h) (D:=(p a).totalDegree) (B:=1) (C:=C)
    hP hsize hhc hdc (simplexMass_nonneg _) (hmass.trans (Real.exp_le_exp.mpr hbound))
    zero_le_one (by simpa using hC.trans hmC) (zero_le_one.trans hC) (by simpa using hmC)
  exact (hqm φ).trans (by simpa only [pow_zero,one_mul,one_pow,mul_one] using hh')

#print axioms psiDyadicStage
end Q484.Signed.Direct
