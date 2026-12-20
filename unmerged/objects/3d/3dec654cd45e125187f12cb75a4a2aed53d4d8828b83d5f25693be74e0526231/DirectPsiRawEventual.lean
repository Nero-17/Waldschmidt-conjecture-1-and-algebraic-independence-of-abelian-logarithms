import Q484.SignedFull.DirectPsiRawActualPriced
import Q484.SignedFull.DirectPsiModelRecv
import Q484.Division.ReceivePadic
namespace Q484.Signed.Direct
open Q484.HeightDisk MvPolynomial Q484.Crystal Q484.CrystalFull Q484.HeightGrid
open Q484.Readout Q484.Height.MarkedProjection Q484.Division Q484.Local
open NumberField IsDedekindDomain Filter Q484.Scales
open scoped NumberField
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 4800000
theorem psiRawEventual {m Δ : ℕ → ℕ} (scale : PaperScale m Δ) (a : ℕ)
    {α : ℝ} (hα : 0 < α) (p : ℕ) [hp : Fact p.Prime] :
    ∀ᶠ r in atTop,
    let recv := (m r:ℝ)*smoothR (m r)^(a+200)
    let P₀ := precision α (m r) (Δ r)
    ∀ {I J F Base : Type} [NormedField F] [NumberField F] [Field Base] [NumberField Base]
    [Algebra Base F] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (v : ↥(receivingPlaces F place)),
    ∀ {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] (σ : F →+* K)
    (hσ : ∀ x, ‖σ x‖ = ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm v)) x‖)
    (E : WeierstrassCurve F) (W₀ T₀ : PowerSeries F)
    (h1 : IsIntegral ℤ E.a₁) (h2 : IsIntegral ℤ E.a₂) (h3 : IsIntegral ℤ E.a₃)
    (h4 : IsIntegral ℤ E.a₄) (h6 : IsIntegral ℤ E.a₆)
    (hw : LongWEquation E W₀) (hflow : PowerSeries.derivative (PowerSeries.X*T₀) =
      PowerSeries.subst (PowerSeries.X*T₀) (longField E W₀)),
    let S := scalarSeries (longX W₀⁻¹ T₀ E.b₂)
    let g₂ := E.c₄/12
    ∀ {d : ℕ} [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (x : ChosenGenerator I J → F) (n : ℕ) (z : MarkParam I J → K) (c t : I → F)
    (row col : J → I) (y : I → Fin 3 → K) (e : Fin d ≃ Col I J)
    (u : I → Fin 3 → F) (ρ : J → F)
    [Nonempty (MarkParam I J)] [Fintype I] {L : PsiAxis I → Type} (axis : Sigma L ≃ J) (B : ℕ)
    (hc : ∀ i, ‖σ (c i)‖ * (p:ℝ)^6 < 1 ∧ σ (c i) ≠ 0)
    (hkernel : ∀ i m, ‖σ ((psiHKernel g₂ i).coeff m)‖ ≤ ((p:ℝ)^(B+1))^(i+1))
    (hq : ∀ i, ‖z (.inl (.inl (i,0)))‖ ≤ ((p:ℝ)^(B+15))⁻¹)
    (hscalar : ‖σ (x (.inl ()))‖ ≤ 1)
    (ht : ∀ j, ‖(n:K) * z (.inl (.inr j))‖ ≤ ((p:ℝ)^6)⁻¹)
    (X₀ Y₀ b : I → ℕ → K) (jet : ∀ i, HJet (X₀ i) (Y₀ i) (b i) (σ g₂))
    (hx : ∀ i, ‖X₀ i 0‖ ≤ (p:ℝ)^3) (hy : ∀ i, ‖Y₀ i 0‖ ≤ ((p:ℝ)^3)^2)
    (hb : ∀ i, ‖b i 0‖ ≤ (p:ℝ)^3) (hg : ‖σ g₂ / 2‖ ≤ ((p:ℝ)^3)^3)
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
      HJet X₀ Y₀ b (σ g₂) ∧ y (row j) = ![X₀ 0,Y₀ 0,b 0] ∧
      (∀ m, ‖X₀ m‖ ≤ ((p:ℝ)^3)^(m+1)) ∧ ‖Y₀ 0‖ ≤ ((p:ℝ)^3)^2 ∧ ‖b 0‖ ≤ (p:ℝ)^3 ∧
      X₀ 0 ≠ a ∧ Y₀ 0^2 - 4*X₀ 0^3 + 2*(σ g₂/2)*X₀ 0 = v^2 - 4*a^3 + 2*(σ g₂/2)*a ∧
      σ (x (.inr (.inr (j,true)))) * NormedSpace.exp r *
        hValue (PowerSeries.map σ S * hExpSeries (hJetKernel X₀ (b 0))) q = σ (ρ j) ∧
      jetShift X₀ q 0 = X₁ ∧ jetShift Y₀ q 0 = -Y₀ 0 + 2*l*(X₀ 0-X₁) ∧
      jetShiftB b q 0 0 = b 0 - z (.inr (col j)) - l) 
    (f : MvPolynomial (Unit × P L) F) (k : Fin d → ℕ)
    (D J₀ bits : ℕ) (gain : ℝ)
    (hzright : ∀ i, ‖z (.inr i)‖ ≤ 1)
    (hd : f.totalDegree ≤ D) (hk : (∑ i, k i) ≤ J₀)
    (hgain : 0 < gain)
    (hbase : ∀ i, ‖σ (x i)‖ ≤ Real.exp (6 * Real.log p))
    (hz₀ : ∀ j, ‖z (.inl j)‖ ≤ ((p:ℝ)^24)⁻¹ * (2:ℝ)^(-gain))
    (hc₀ : ∀ i, ‖σ (c i)‖ ≤ ((p:ℝ)^24)⁻¹ * (2:ℝ)^(-gain))
    (hclear : gridIdealClear (Ideal.span {((2:𝓞 F)^bits)}) f)
    (hd' : (D:ℝ) ≤ m r*smoothR (m r)^(a+7))
    (hj' : (J₀:ℝ) ≤ m r*smoothR (m r)^(a+7))
    (hb' : bits*Real.log 2 ≤ m r*smoothR (m r)^(a+7)),
    let T := psiChartSeries g₂ n row col S axis f
    let W := chosenGeneratorField (I:=I) (J:=J) (n:F) g₂
    let poly := jetCut ((chosenPsiSeries e row col W x (chosenTotalTerms T) (chosenTotalCoeff T)
      chosenTotalIndex k).layer c) (seriesCutOrder gain P₀)
    let raw := Q484.Local.letterCoeff f (rawPsiCoord x n g₂ c t row col e u
      (fun j s => if s then ρ j else (ρ j)⁻¹) axis) k
    ‖σ raw - eval z (MvPolynomial.map σ poly)‖ ≤ (2:ℝ)^(-40*P₀) ∧
      ‖σ raw‖ ≤ (2:ℝ)^recv := by
  filter_upwards [scale.m_top.eventually (psiRawTailBudget p a),
    psiRawTailPrecision scale a hα] with r budget hrp
  intro recv P₀ I J F Base _ _ _ _ _ place _ _ v K _ _ _ _ _ σ hσ E W₀ T₀ h1 h2 h3 h4 h6 hw hflow S g₂
  intro d _ _ _ _ x n z c t row col y e u ρ _ _ L axis B hc hkernel hq hscalar ht
  intro X₀ Y₀ b jet hx hy hb hg hz hstart hend hu hr h f k D J₀ bits gain hzright hd hk hgain
  intro hbase hz₀ hc₀ hclear hd' hj' hb'
  have hG : Real.log (max 1 ‖σ (g₂/2)‖) ≤ 9*Real.log p := by
    have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
    rw [map_div₀,map_ofNat]
    have hh := Real.log_le_log (by positivity : 0 < max 1 ‖σ g₂ / 2‖)
      (max_le (one_le_pow₀ (one_le_pow₀ hp1)) hg)
    rw [Real.log_pow,Real.log_pow] at hh
    exact hh.trans_eq (by norm_num <;> ring)
  have hpos : 0 ≤ P₀ := le_trans (show 0 ≤ recv by
    have := smoothR_pos (m r)
    unfold recv
    positivity) hrp
  exact psiRawActualPriced x σ n g₂ z c t row col S y e u ρ axis p B hc hkernel hq hscalar ht
    X₀ Y₀ b jet hx hy hb hg hz hstart hend hu
    (psiModelUnitBound E W₀ T₀ h1 h2 h3 h4 h6 hw hflow p σ) hr h f k D J₀ bits recv gain P₀
    hzright hd hk hgain hpos hrp hbase hz₀ hc₀ (budget D J₀ bits _ hG hd' hj' hb')
    (fun i j k => (hσ _).trans_le (psiChartSeries_model_recv E W₀ T₀ h1 h2 h3 h4 h6 hw hflow p place v n row col axis hclear i j k))
#print axioms psiRawEventual
end Q484.Signed.Direct

