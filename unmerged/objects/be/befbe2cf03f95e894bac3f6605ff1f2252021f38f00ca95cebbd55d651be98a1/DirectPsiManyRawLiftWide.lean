import Q484.SignedFull.DirectPsiManyRawRatEventualWide
import Q484.SignedFull.DirectPsiManyRowStreamLift
namespace Q484.Signed.Direct
open Q484.HeightDisk MvPolynomial Q484.Crystal Q484.CrystalFull Q484.HeightGrid
open Q484.Readout Q484.Height.MarkedProjection Q484.Division Q484.Local
open NumberField IsDedekindDomain Filter Q484.Scales
open scoped NumberField
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 4800000
theorem psiManyRawLiftWide {m Δ : ℕ → ℕ} (scale : PaperScale m Δ) (a : ℕ)
    {α : ℝ} (hα : 0 < α) (p : ℕ) [hp : Fact p.Prime] (A₁ : ℕ) :
    ∀ᶠ r in atTop,
    let recv := (m r:ℝ)*smoothR (m r)^(a+200)
    let P₀ := precision α (m r) (Δ r)
    ∀ {I J F Base : Type} [Field F] [NumberField F] [Field Base] [NumberField Base]
    [Algebra Base F] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (v : ↥(primesOverFinset place (𝓞 F))),
    ∀ {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] (τ : receiveField F p place v →+* K)
    (hτ : ∀ a, ‖τ a‖ = ‖a‖),
    let σ := τ.comp (algebraMap F (receiveField F p place v))
    ∀ (E : I → WeierstrassCurve ℚ) (W₀ T₀ : I → PowerSeries ℚ)
    (h1 : ∀ i, IsIntegral ℤ (E i).a₁) (h2 : ∀ i, IsIntegral ℤ (E i).a₂)
    (h3 : ∀ i, IsIntegral ℤ (E i).a₃) (h4 : ∀ i, IsIntegral ℤ (E i).a₄)
    (h6 : ∀ i, IsIntegral ℤ (E i).a₆) (hw : ∀ i, LongWEquation (E i) (W₀ i))
    (hflow : ∀ i, PowerSeries.derivative (PowerSeries.X*T₀ i) = PowerSeries.subst (PowerSeries.X*T₀ i) (longField (E i) (W₀ i))),
    let S := fun i : I => PowerSeries.map (algebraMap ℚ F)
      (scalarSeries (longX (W₀ i)⁻¹ (T₀ i) (E i).b₂))
    ∀ (g₂ : PsiAxis I → F) (hgmove : ∀ i, g₂ (.inl i) = algebraMap ℚ F ((E i).c₄/12))
    {d : ℕ} [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (x : ChosenGenerator I J → F) (n : ℕ) (z₀ : MarkParam I J → receiveField F p place v), let z := τ ∘ z₀
    ∀ (c t : I → F)
    (row col : J → I) (y : I → Fin 3 → K) (e : Fin d ≃ Col I J)
    (u : I → Fin 3 → F) (ρ : J → F)
    [Nonempty (MarkParam I J)] [Fintype I] {L : PsiAxis I → Type} (axis : Sigma L ≃ J) (B : ℕ)
    (hc : ∀ i, ‖σ (c i)‖ * (p:ℝ)^6 < 1 ∧ σ (c i) ≠ 0)
    (hkernel : ∀ a : I, ∀ i m, ‖σ ((psiHKernel (g₂ (.inl a)) i).coeff m)‖ ≤ ((p:ℝ)^(B+1))^(i+1))
    (hq : ∀ i, ‖z (.inl (.inl (i,0)))‖ ≤ ((p:ℝ)^(B+15))⁻¹)
    (hscalar : ‖σ (x (.inl ()))‖ ≤ 1)
    (ht : ∀ j, ‖(n:K) * z (.inl (.inr j))‖ ≤ ((p:ℝ)^6)⁻¹)
    (X₀ Y₀ b : I → ℕ → K) (jet : ∀ i, HJet (X₀ i) (Y₀ i) (b i) (σ (g₂ (.inl i))))
    (hx : ∀ i, ‖X₀ i 0‖ ≤ (p:ℝ)^3) (hy : ∀ i, ‖Y₀ i 0‖ ≤ ((p:ℝ)^3)^2)
    (hb : ∀ i, ‖b i 0‖ ≤ (p:ℝ)^3) (hg : ∀ i, ‖σ (g₂ i) / 2‖ ≤ ((p:ℝ)^3)^3)
    (hz : ∀ i a, ‖chosenShiftBase x σ n z i a‖ ≤ ((p:ℝ)^6)⁻¹)
    (hstart : ∀ i r, σ (x (directPsiAxis i r)) = ![b i 0,X₀ i 0,Y₀ i 0] r)
    (hend : ∀ i, y i = let t := chosenShiftBase x σ n z i
      ![jetShift (X₀ i) (t 0) 0,jetShift (Y₀ i) (t 0) 0,jetShiftB (b i) (t 0) (t 1) 0])
    (hu : ∀ i r, y i r = σ (u i r))
    (hr : ∀ j, x (.inr (.inr (j,true))) * x (.inr (.inr (j,false))) = 1)
    (h : ∀ j,
      let a := (σ (c (col j)))⁻¹
      let v := σ (t (col j))
      let q := z (.inl (.inl (col j,0)))
      let r := σ (n:F) * σ (x (.inl ())) * z (.inl (.inr j))
      ∃ X₀ Y₀ b : ℕ → K,
      let l := (Y₀ 0-v)/(2*(X₀ 0-a))
      let X₁ := l^2-X₀ 0-a
      HJet X₀ Y₀ b (σ (g₂ (.inl (row j)))) ∧ y (row j) = ![X₀ 0,Y₀ 0,b 0] ∧
      (∀ m, ‖X₀ m‖ ≤ ((p:ℝ)^3)^(m+1)) ∧ ‖Y₀ 0‖ ≤ ((p:ℝ)^3)^2 ∧ ‖b 0‖ ≤ (p:ℝ)^3 ∧
      X₀ 0 ≠ a ∧ Y₀ 0^2 - 4*X₀ 0^3 + 2*(σ (g₂ (.inl (row j)))/2)*X₀ 0 = v^2 - 4*a^3 + 2*(σ (g₂ (.inl (row j)))/2)*a ∧
      σ (x (.inr (.inr (j,true)))) * NormedSpace.exp r *
        hValue (PowerSeries.map σ (S (row j)) * hExpSeries (hJetKernel X₀ (b 0))) q = σ (ρ j) ∧
      jetShift X₀ q 0 = X₁ ∧ jetShift Y₀ q 0 = -Y₀ 0 + 2*l*(X₀ 0-X₁) ∧
      jetShiftB b q 0 0 = b 0 - z (.inr (col j)) - l) 
    (f : MvPolynomial (Unit × P L) F) (k : Fin d → ℕ)
    (D J₀ bits : ℕ) (gain : ℝ)
    (hzright : ∀ i, ‖z (.inr i)‖ ≤ (p:ℝ)^A₁)
    (hd : f.totalDegree ≤ D) (hk : (∑ i, k i) ≤ J₀)
    (hgain : 0 < gain)
    (hbase : ∀ i, ‖σ (x i)‖ ≤ Real.exp (6 * Real.log p))
    (hz₀ : ∀ j, ‖z (.inl j)‖ ≤ ((p:ℝ)^24)⁻¹ * (2:ℝ)^(-gain))
    (hc₀ : ∀ i, ‖σ (c i)‖ ≤ ((p:ℝ)^24)⁻¹ * (2:ℝ)^(-gain))
    (hclear : gridIdealClear (Ideal.span {((2:𝓞 F)^bits)}) f)
    (hd' : (D:ℝ) ≤ m r*smoothR (m r)^(a+7))
    (hj' : (J₀:ℝ) ≤ m r*smoothR (m r)^(a+7))
    (hb' : bits*Real.log 2 ≤ m r*smoothR (m r)^(a+7)),
    let T := psiManyChartSeries (fun i => g₂ (.inl i)) n row col S axis f
    let W := chosenManyGeneratorField (I:=I) (J:=J) (n:F) g₂
    let poly := jetCut ((chosenPsiSeries e row col W x (chosenTotalTerms T) (chosenTotalCoeff T)
      chosenTotalIndex k).layer c) (seriesCutOrder gain P₀)
    ∀ (gen : Unit × P L → (Fin d → ℕ) → F)
      (shiftPoly : MvPolynomial (MarkParam I J) F),
    gen = rawPsiManyCoord x n g₂ c t row col e u (fun j s => if s then ρ j else (ρ j)⁻¹) axis →
    shiftPoly = poly →
    ‖σ (Q484.Local.letterCoeff f gen k) - eval (τ ∘ z₀) (MvPolynomial.map σ shiftPoly)‖ ≤
      (2:ℝ)^(-40*P₀) ∧ ‖σ (Q484.Local.letterCoeff f gen k)‖ ≤ (2:ℝ)^recv := by
  filter_upwards [psiManyRawRatEventualWide scale a hα p A₁] with r core
  intro recv P₀ I J F Base _ _ _ _ _ place _ _ v K _ _ _ _ _ τ hτ σ E W₀ T₀ h1 h2 h3 h4 h6 hw hflow S g₂ hgmove
  intro d _ _ _ _ x n z₀ z c t row col y e u ρ _ _ L axis B hc hkernel hq hscalar ht
  intro X₀ Y₀ b jet hx hy hb hg hz hstart hend hu hr h f k D J₀ bits gain hzright hd hk hgain
  intro hbase hz₀ hc₀ hclear hd' hj' hb' T W poly gen shiftPoly hgen hpoly
  rw [hgen,hpoly]
  have hσ : ∀ a, ‖σ a‖ = ‖algebraMap F (receiveField F p place
      ((receivingIndex F place).symm (receivingIndex F place v))) a‖ := by
    intro a
    rw [Equiv.symm_apply_apply]
    exact hτ _
  exact core place (receivingIndex F place v) σ hσ E W₀ T₀ h1 h2 h3 h4 h6 hw hflow g₂ hgmove
    x n z c t row col y e u ρ axis B hc hkernel hq hscalar ht X₀ Y₀ b jet hx hy hb hg hz hstart
    hend hu hr h f k D J₀ bits gain hzright hd hk hgain hbase hz₀ hc₀ hclear hd' hj' hb'
#print axioms psiManyRawLiftWide
end Q484.Signed.Direct

