import Q484.HeightFull.ChosenManyPsiDyadicStage
import Q484.SingleCrystal.ChainManyDyadicFamily
namespace Q484.Signed.Direct
open Q484.Height Q484.HeightDisk Q484.HeightGrid Q484.Crystal NumberField
open ComplexFactor MarkedProjection Q484.Scales Q484.CompareFull Filter MvPolynomial
open Q484.QuantTheta Q484.Mixed Q484.Main Q484.Arch Q484.Readout Q484.FourierCut Q484.ChartPhysical Q484.Smooth
set_option maxHeartbeats 5100000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
variable {I : Type} [Fintype I] {K : PsiAxis I → Type} [∀ i, Fintype (K i)] {n : ℕ}
  {seq Δ : ℕ → ℕ}

theorem psiManyDyadicFamily (model : I → WeierstrassCurve ℚ) (W₀ T : I → PowerSeries ℚ)
    (h1 : ∀ i, IsIntegral ℤ (model i).a₁) (h2 : ∀ i, IsIntegral ℤ (model i).a₂) (h3 : ∀ i, IsIntegral ℤ (model i).a₃)
    (h4 : ∀ i, IsIntegral ℤ (model i).a₄) (h6 : ∀ i, IsIntegral ℤ (model i).a₆)
    (hw : ∀ i, LongWEquation (model i) (W₀ i)) (hflow : ∀ i, PowerSeries.derivative (PowerSeries.X*T i) = PowerSeries.subst (PowerSeries.X*T i) (longField (model i) (W₀ i)))
    (n₀ : ℕ) (scale : PaperScale seq Δ) {α C₁ : ℝ} (hα : 0 ≤ α) (hc : 1 ≤ C₁)
    (E : PsiAxis I → EllipticChart K) (e : AnalyticIndex K ≃ Fin n)
    (P₀ : Matrix (Fin n) (Fin n) ℂ) (s : Fin n → Bool)
    (hP : IsUnit P₀.det) (htor : modeTorColumns P₀ e)
    (periods : PsiAxis I → FW.Periods) (S : PsiAxis I → Finset ℂ)
    (fw : ∀ i, FW.OneVariable (periods i) (S i)) (hadd : ∀ i, FW.Addition (periods i) (E i) i (S i))
    (p v b : ℕ) (hv : 1 ≤ v) (hb : v+3 ≤ b)
    (cost : PsiAxis I → ℝ) (hcost : ∀ i, 0 ≤ cost i) :
    let unit := fun i => scalarSeries (longX (W₀ i)⁻¹ (T i) (model i).b₂)
    ∀ᶠ i in atTop,
    let m := seq i
    let B := precision α m (Δ i)
    let cut := ⌈C₁*B⌉₊
    let R := smoothR m
    let r := (R^v)⁻¹
    let A := periodForms e P₀ s
    ∀ (ι F : Type) [Field F] [NumberField F] (ρ : F →+* ℂ) (ii : F), ρ ii = Complex.I →
    ∀ (w : ι → BoundedFrequency n m) (X : Set (Fin n → ℂ)) (W : ℝ),
    1 ≤ W → W ≤ (m:ℝ)^p →
    (∀ i (u : BoundedFrequency n m), FW.Hyp (periods i) (S i)
      (FW.factor (E i) i (modeA P₀ u e i) (modeB P₀ u e i) (modeH u e i)) r
      (Real.exp (cost i * m/r))) →
    (∀ x ∈ X, A.manySafe E x) →
    (∀ i, ∀ x ∈ X, FW.away (periods i) (S i) (4*r) (A.z i x)) →
    (∀ x : X, ∀ j, ‖A.manyChart E x j‖ ≤ W) →
    (∀ x ∈ X, ‖A.x x‖ ≤ R^v ∧ ∀ i, ‖A.t i x - (E i).ζ (A.z i x)‖ ≤ R^v) →
    ∃ (Q : ι → MvPolynomial (Unit × P K) F) (D bits : ℕ) (G : ℝ),
    0 ≤ G ∧ (∀ u, (Q u).totalDegree ≤ D) ∧
    (∀ u j, ∃ a c : ℤ, (2:F)^bits * (Q u).coeff j = (a:F) + (c:F)*ii) ∧
    (∀ (ψ : F →+* ℂ) u j, ‖ψ ((Q u).coeff j)‖ ≤ Real.exp G) ∧
    (D:ℝ) ≤ (m:ℝ)*R^(b+7) ∧ G + bits * Real.log 2 ≤ (m:ℝ)*R^(b+7) ∧
    (let den := Ideal.span {((2:𝓞 F)^bits)} * Ideal.span {((24^cut*(2*cut).factorial^3:ℕ):𝓞 F)};
    (cut:ℝ) ≤ B*R^2 ∧ den ≠ ⊥ ∧ normalizedLogNorm den ≤ B*R^(b+8) ∧
    ∀ {J : Type} (row col : J → I) (e : Sigma K ≃ J) (a : ι) (h : ℕ), h ≤ cut →
      ∀ t : MarkParam I J →₀ ℕ,
      let q := chosenTotalCoeff (psiManyChartSeries (fun i => algebraMap ℚ F ((model i).c₄/12)) n₀ row col
        (fun i => PowerSeries.map (algebraMap ℚ F) (unit i)) e (Q a)) h t
      gridIdealClear den q ∧ (q.totalDegree:ℝ) ≤ B*R^(b+8) ∧
      ∀ φ : F →+* ℂ, simplexMass (MvPolynomial.map φ q) ≤ Real.exp (B*R^(b+14))) ∧
    ∀ u x, x ∈ X → ‖eval (A.manyChart E x) (MvPolynomial.map ρ (Q u)) -
      Complex.exp (sourceModeLinear (w u) x)‖ ≤ (1/2 : ℝ)^⌈(m:ℝ)*R^b⌉₊ := by
  intro unit
  filter_upwards [psiManyDyadicStage model W₀ T h1 h2 h3 h4 h6 hw hflow n₀ scale hα hc b K,
    scale.m_top.eventually (hpManyDyadicFamily E e P₀ s hP htor periods S fw hadd p v b hv hb cost hcost)]
    with i stage family
  intro m B cut R r A ι F _ _ ρ ii hi w X W hW hWp hmode hs haw hval hsize
  obtain ⟨Q,D,bits,G,hg,hdeg,hdy,ha,hD,hG,herr⟩ :=
    family ι F ρ ii hi w X W hW hWp hmode hs haw hval hsize
  exact ⟨Q,D,bits,G,hg,hdeg,hdy,ha,hD,hG,
    stage ρ ii hi Q D bits G hg hdeg hdy ha hD hG,herr⟩
#print axioms psiManyDyadicFamily
end Q484.Signed.Direct
