import Q484.SignedFull.DirectPsiRawTailBudgetWide
import Q484.SignedFull.DirectPsiManyShearWide
import Q484.SignedFull.DirectPsiManyModelRecv
import Q484.SignedFull.DirectPsiManyShear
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
theorem psiManyRawTailCoreWide {m Δ : ℕ → ℕ} (scale : PaperScale m Δ) (a : ℕ)
    {α : ℝ} (hα : 0 < α) (p : ℕ) [hp : Fact p.Prime] (A₁ : ℕ) :
    ∀ᶠ r in atTop,
    let recv := (m r:ℝ)*smoothR (m r)^(a+200)
    let P₀ := precision α (m r) (Δ r)
    ∀ {I J F Base : Type} [NormedField F] [NumberField F] [Field Base] [NumberField Base]
    [Algebra Base F] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (v : ↥(receivingPlaces F place)),
    ∀ {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] (σ : F →+* K)
    (hσ : ∀ x, ‖σ x‖ = ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm v)) x‖)
    (E : PsiAxis I → WeierstrassCurve F) (W₀ T₀ : PsiAxis I → PowerSeries F)
    (h1 : ∀ i, IsIntegral ℤ (E i).a₁) (h2 : ∀ i, IsIntegral ℤ (E i).a₂)
    (h3 : ∀ i, IsIntegral ℤ (E i).a₃) (h4 : ∀ i, IsIntegral ℤ (E i).a₄)
    (h6 : ∀ i, IsIntegral ℤ (E i).a₆) (hw : ∀ i, LongWEquation (E i) (W₀ i))
    (hflow : ∀ i, PowerSeries.derivative (PowerSeries.X*T₀ i) = PowerSeries.subst (PowerSeries.X*T₀ i) (longField (E i) (W₀ i))),
    let S := fun i : I => scalarSeries (longX (W₀ (.inl i))⁻¹ (T₀ (.inl i)) (E (.inl i)).b₂)
    let g₂ := fun i => (E i).c₄/12
    ∀ {d : ℕ} [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (x : ChosenGenerator I J → F) (n : ℕ) (z : MarkParam I J → K) (c : I → F)
    (row col : J → I) (e : Fin d ≃ Col I J)
    [Nonempty (MarkParam I J)] [Fintype I] {L : PsiAxis I → Type} (axis : Sigma L ≃ J)
    (hg : ∀ i, ‖σ (g₂ i) / 2‖ ≤ ((p:ℝ)^3)^3)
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
    ∀ raw : F, HasSum (fun h => eval₂Hom σ z ((chosenPsiSeries e row col W
      x (chosenTotalTerms T) (chosenTotalCoeff T) chosenTotalIndex k).layer c h)) (σ raw) →
    ‖σ raw - eval z (MvPolynomial.map σ poly)‖ ≤ (2:ℝ)^(-40*P₀) ∧
      ‖σ raw‖ ≤ (2:ℝ)^recv := by
  filter_upwards [scale.m_top.eventually (psiRawTailBudgetWide p a A₁),
    psiRawTailPrecision scale a hα] with r budget hrp
  intro recv P₀ I J F Base _ _ _ _ _ place _ _ v K _ _ _ _ _ σ hσ E W₀ T₀ h1 h2 h3 h4 h6 hw hflow S g₂
  intro d _ _ _ _ x n z c row col e _ _ L axis hg f k D J₀ bits gain hzright hd hk hgain
  intro hbase hz₀ hc₀ hclear hd' hj' hb'
  have hpos : 0 ≤ P₀ := le_trans (show 0 ≤ recv by
    have := smoothR_pos (m r)
    unfold recv
    positivity) hrp
  intro T W poly raw
  have hcoeff (i j k) := (hσ _).trans_le (psiManyChartSeries_model_recv
    (fun x : I => E (.inl x)) (fun x => W₀ (.inl x)) (fun x => T₀ (.inl x))
    (fun x => h1 (.inl x)) (fun x => h2 (.inl x)) (fun x => h3 (.inl x))
    (fun x => h4 (.inl x)) (fun x => h6 (.inl x)) (fun x => hw (.inl x))
    (fun x => hflow (.inl x)) p place v n row col axis hclear i j k)
  let U : ℝ := 6 * Real.log p
  let G := (9+(A₁:ℝ))*Real.log p
  let H := Real.log 24 + 6 * Real.log p
  let l : ℕ := 24
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp.out.one_le
  have hu₀ : 0 ≤ U := mul_nonneg (by norm_num) (Real.log_nonneg hp1)
  have hg₀ : 0 ≤ G := mul_nonneg (by positivity) (Real.log_nonneg hp1)
  have hslope : H+2*U ≤ (l:ℝ)*Real.log p := by
    simpa [l,H,U] using psiRawTailSlope p
  have hzunit : ∀ i, ‖z i‖ ≤ (p:ℝ)^A₁ := by
    rintro (i|i)
    · refine le_trans ?_ (one_le_pow₀ hp1)
      exact (hz₀ i).trans (mul_le_one₀ (inv_le_one_of_one_le₀ (one_le_pow₀ hp1))
        (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)))
    · exact hzright i
  have hrecv := budget D J₀ bits G le_rfl hd' hj' hb'
  obtain ⟨he,hw'⟩ := psiManyShearWide e row col σ z n g₂ A₁ p hzunit hg
  intro hsum
  refine psiRawTail p e row col W x (chosenTotalTerms T) (chosenTotalCoeff T) chosenTotalIndex k
    c σ z raw J₀ 2 (fun i => D+2*i) G U ((p:ℝ)^l)⁻¹ recv gain P₀ hk ?_ hg₀ hu₀
    (by positivity) hgain hpos hrp hbase hz₀ hc₀ ?_ he hw' hsum
  · intro i j _
    exact (psiManyChartSeries_degree (fun i => g₂ (.inl i)) n row col S axis f i j).trans (by omega)
  · intro i j _ m
    refine psiRawTailPrice_nat _ p D 2 J₀ bits i 0 H U G l recv ?_ ?_ ?_
    · simpa [T,g₂,S] using hcoeff i j m
    · simpa [U,G] using hrecv
    · simpa using hslope
#print axioms psiManyRawTailCoreWide
end Q484.Signed.Direct


