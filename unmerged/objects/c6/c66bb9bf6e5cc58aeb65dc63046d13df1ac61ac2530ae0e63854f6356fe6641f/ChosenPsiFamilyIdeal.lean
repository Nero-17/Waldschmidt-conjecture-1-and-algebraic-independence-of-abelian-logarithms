import Q484.HeightFull.ChosenPsiChartUniform
namespace Q484.Signed.Direct
open Q484.HeightDisk Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal Q484.Smooth
open PowerSeries NumberField Q484.Local
set_option maxHeartbeats 1800000

theorem psiFamily_dyadic_clear {F V ι : Type} [Field F] [NumberField F]
    (ρ : F →+* ℂ) (ii : F) (hi : ρ ii = Complex.I)
    (bits : ℕ) (p : ι → MvPolynomial V F)
    (hd : ∀ u e, ∃ a c : ℤ, (2:F)^bits * (p u).coeff e = (a:F) + (c:F)*ii) :
    ∀ u m, IdealClears (Ideal.span {((2:𝓞 F)^bits)}) ((p u).coeff m) := by
  have hi' : IsIntegral ℤ ii := by
    apply IsIntegral.of_pow (n:=2) (by decide)
    have he : ii^2 = -1 := ρ.injective (by rw [map_pow,hi,Complex.I_sq,map_neg,map_one])
    rw [he]
    exact isIntegral_one.neg
  intro u m
  obtain ⟨a,c,h⟩ := hd u m
  rw [show (2:𝓞 F)^bits = (↑((2:ℕ)^bits) : 𝓞 F) by simp]
  apply idealClears_natCast
  rw [Nat.cast_pow,Nat.cast_ofNat,h]
  let S := (integralClosure ℤ F).toSubring
  have hz (n : ℤ) : (n : F) ∈ S := by
    have hn : n • (1 : F) ∈ S := S.toAddSubgroup.zsmul_mem S.one_mem n
    rwa [zsmul_eq_mul,mul_one] at hn
  exact S.add_mem (hz a) (S.mul_mem (hz c) hi')
#print axioms psiFamily_dyadic_clear

theorem psiFamilyIdeal {F V ι : Type} [Field F] [NumberField F]
    (p : ι → MvPolynomial V F) (bits : ℕ)
    (clear : ∀ u m, IdealClears (Ideal.span {((2:𝓞 F)^bits)}) ((p u).coeff m)) :
    let D := Ideal.span {((2:𝓞 F)^bits)}
    D ≠ ⊥ ∧ normalizedLogNorm D = bits * Real.log 2 ∧ ∀ u, gridIdealClear D (p u) := by
  intro D
  have hn : 0 < (2:ℕ)^bits := by positivity
  letI : NeZero ((2:ℕ)^bits) := ⟨hn.ne'⟩
  have he : D = Ideal.span {(↑((2:ℕ)^bits) : 𝓞 F)} := by simp [D]
  refine ⟨he.symm ▸ natCast_span_ne_bot hn,?_,clear⟩
  rw [he,normalizedLogNorm_natCast,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]

theorem psiChartFamily_priced (E : WeierstrassCurve ℚ) (W T : PowerSeries ℚ)
    (h1 : IsIntegral ℤ E.a₁) (h2 : IsIntegral ℤ E.a₂) (h3 : IsIntegral ℤ E.a₃)
    (h4 : IsIntegral ℤ E.a₄) (h6 : IsIntegral ℤ E.a₆)
    (hw : LongWEquation E W) (hflow : derivative (X*T) = subst (X*T) (longField E W))
    (n₀ : ℕ) :
    let u := scalarSeries (longX W⁻¹ T E.b₂)
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ {F I J ι : Type} [Field F] [NumberField F] {K : PsiAxis I → Type}
      (row col : J → I) (e : Sigma K ≃ J) (p : ι → MvPolynomial (Unit × P K) F)
      (bits : ℕ), (∀ a m, IdealClears (Ideal.span {((2:𝓞 F)^bits)}) ((p a).coeff m)) → ∀ cut : ℕ,
      let D := Ideal.span {((2:𝓞 F)^bits)}
      let den := D * Ideal.span {((24^cut * (2*cut).factorial^3 : ℕ) : 𝓞 F)}
      let z := fun a => psiChartSeries (algebraMap ℚ F (E.c₄/12)) n₀ row col
        (PowerSeries.map (algebraMap ℚ F) u) e (p a)
      den ≠ ⊥ ∧ normalizedLogNorm den = bits * Real.log 2 +
        ((cut:ℝ) * Real.log 24 + 3 * Real.log ((2*cut).factorial:ℝ)) ∧
      ∀ a, ∀ h ≤ cut, ∀ t : MarkParam I J →₀ ℕ,
        let q := chosenTotalCoeff (z a) h t
        gridIdealClear den q ∧ q.totalDegree ≤ 2*h+(p a).totalDegree ∧
        ∀ φ : F →+* ℂ, simplexMass (MvPolynomial.map φ q) ≤
          simplexMass (MvPolynomial.map φ (p a)) * 2^(p a).totalDegree * C₀^h := by
  intro u
  obtain ⟨C₀,hC,priced⟩ := psiChartSeries_priced E W T h1 h2 h3 h4 h6 hw hflow n₀
  refine ⟨C₀,hC,?_⟩
  intro F I J ι _ _ K row col e p bits clear cut D den z
  obtain ⟨hD,hprice,hp⟩ := psiFamilyIdeal p bits clear
  obtain ⟨hne,hcost⟩ := psiResult_double_cost hD (b:=24) (by decide) 3 cut
  refine ⟨hne,?_,fun a => (priced row col e (p a) D hD (hp a) cut).2.2⟩
  rw [hprice] at hcost
  simpa [den,D] using hcost
#print axioms psiFamilyIdeal
#print axioms psiChartFamily_priced
end Q484.Signed.Direct
