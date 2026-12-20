import Q484.SignedFull.DirectPsiManyRawLiftWide
import Q484.SignedFull.DirectPsiManyRawInitial
import Q484.SignedFull.DirectPsiModelKernel
open Q484.Upper Q484.Height
open scoped Classical
namespace Q484.Signed.Direct
open Q484.HeightDisk MvPolynomial Q484.Crystal Q484.CrystalFull Q484.HeightGrid
open Q484.Readout Q484.Height.MarkedProjection Q484.Division Q484.Local
open NumberField IsDedekindDomain Filter Q484.Scales
open scoped NumberField
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 4800000
theorem psiManyRawLiftInitialWide {m Δ : ℕ → ℕ} (scale : PaperScale m Δ) (a : ℕ)
    {α : ℝ} (hα : 0 < α) (p : ℕ) [hp : Fact p.Prime] (A₁ : ℕ) :
    ∀ᶠ r in atTop,
    let recv := (m r:ℝ)*smoothR (m r)^(a+200)
    let P₀ := precision α (m r) (Δ r)
    ∀ {I F Base : Type} [LinearOrder I] [Field F] [NumberField F] [Field Base] [NumberField Base]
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
    {d : ℕ} [Fintype (PairIndex I)] [DecidableEq (PairIndex I)] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {N : ℕ} [NeZero N] (hN : ¬ p ∣ N)
    {B₀ : PsiAxis I → Type} [∀ i, AddCommGroup (B₀ i)]
    (e : Fin d ≃ Col I (PairIndex I))
    (β : ∀ i, killedBy N (B₀ i) ≃+ ZMod N × ZMod N)
    (coord : ∀ i, B₀ i → Fin 3 → F) (root : ZMod N → F) (hroot : ∀ t, root t ^ N = 1)
    (hcoord : ∀ i (P : B₀ i), N • P = 0 → ∀ r, IsIntegral ℤ (((12*N^4:ℕ):F)*coord i P r))
    (E₁ : PsiAxis I → WeierstrassCurve F)
    (ha1 : ∀ i, IsIntegral ℤ (E₁ i).a₁) (ha2 : ∀ i, IsIntegral ℤ (E₁ i).a₂)
    (ha3 : ∀ i, IsIntegral ℤ (E₁ i).a₃) (ha4 : ∀ i, IsIntegral ℤ (E₁ i).a₄)
    (hE : ∀ i, g₂ i = (E₁ i).c₄/12)
    (w : Multiplicative (Fin d → ZMod N)),
    let x := chosenManyGeneratorPoint e β coord root w
    ∀ (n : ℕ) (z₀ : MarkParam I (PairIndex I) → receiveField F p place v), let z := τ ∘ z₀
    ∀ (c t : I → F)
    (row col : (PairIndex I) → I) (y : I → Fin 3 → K)
    (u : I → Fin 3 → F) (ρ : (PairIndex I) → F)
    [Nonempty (MarkParam I (PairIndex I))] [Fintype I] {L : PsiAxis I → Type} (axis : Sigma L ≃ (PairIndex I))
    (hc : ∀ i, ‖σ (c i)‖ * (p:ℝ)^6 < 1 ∧ σ (c i) ≠ 0)
    (hq : ∀ i, ‖z (.inl (.inl (i,0)))‖ ≤ ((p:ℝ)^(39:ℕ))⁻¹)
    (ht : ∀ j, ‖(n:K) * z (.inl (.inr j))‖ ≤ ((p:ℝ)^6)⁻¹)
    (X₀ Y₀ b : I → ℕ → K) (jet : ∀ i, HJet (X₀ i) (Y₀ i) (b i) (σ (g₂ (.inl i))))
    (hz : ∀ i a, ‖chosenShiftBase x σ n z i a‖ ≤ ((p:ℝ)^6)⁻¹)
    (hstart : ∀ i r, σ (x (directPsiAxis i r)) = ![b i 0,X₀ i 0,Y₀ i 0] r)
    (hend : ∀ i, y i = let t := chosenShiftBase x σ n z i
      ![jetShift (X₀ i) (t 0) 0,jetShift (Y₀ i) (t 0) 0,jetShiftB (b i) (t 0) (t 1) 0])
    (hu : ∀ i r, y i r = σ (u i r))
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
    (hz₀ : ∀ j, ‖z (.inl j)‖ ≤ ((p:ℝ)^24)⁻¹ * (2:ℝ)^(-gain))
    (hc₀ : ∀ i, ‖σ (c i)‖ ≤ ((p:ℝ)^24)⁻¹ * (2:ℝ)^(-gain))
    (hclear : gridIdealClear (Ideal.span {((2:𝓞 F)^bits)}) f)
    (hd' : (D:ℝ) ≤ m r*smoothR (m r)^(a+7))
    (hj' : (J₀:ℝ) ≤ m r*smoothR (m r)^(a+7))
    (hb' : bits*Real.log 2 ≤ m r*smoothR (m r)^(a+7)),
    let T := psiManyChartSeries (fun i => g₂ (.inl i)) n row col S axis f
    let W := chosenManyGeneratorField (I:=I) (J:=(PairIndex I)) (n:F) g₂
    let poly := jetCut ((chosenPsiSeries e row col W x (chosenTotalTerms T) (chosenTotalCoeff T)
      chosenTotalIndex k).layer c) (seriesCutOrder gain P₀)
    ∀ (gen : Unit × P L → (Fin d → ℕ) → F)
      (shiftPoly : MvPolynomial (MarkParam I (PairIndex I)) F),
    gen = rawPsiManyCoord x n g₂ c t row col e u (fun j s => if s then ρ j else (ρ j)⁻¹) axis →
    shiftPoly = poly →
    ‖σ (Q484.Local.letterCoeff f gen k) - eval (τ ∘ z₀) (MvPolynomial.map σ shiftPoly)‖ ≤
      (2:ℝ)^(-40*P₀) ∧ ‖σ (Q484.Local.letterCoeff f gen k)‖ ≤ (2:ℝ)^recv := by
  filter_upwards [psiManyRawLiftWide scale a hα p A₁] with r core
  intro recv P₀ I F Base _ _ _ _ _ _ place _ _ v K _ _ _ _ _ τ hτ σ E W₀ T₀ h1 h2 h3 h4 h6 hw hflow S g₂ hgmove
  intro d _ _ _ _ N _ hN B₀ _ e β coord root hroot hcoord E₁ ha1 ha2 ha3 ha4 hE w x n z₀ z c t row col y u ρ _ _ L axis hc hq ht
  intro X₀ Y₀ b jet hz hstart hend hu h f k D J₀ bits gain hzright hd hk hgain
  intro hz₀ hc₀ hclear hd' hj' hb' T W poly gen shiftPoly hgen hpoly
  obtain ⟨hscalar,hx,hy,hb,hg,hr⟩ := psiManyRawInitial p σ hN e β coord root hroot hcoord E₁ ha1 ha2 ha3 ha4 w X₀ Y₀ b hstart
  have hkernel (i : I) : ∀ j m, ‖σ ((psiHKernel (g₂ (.inl i)) j).coeff m)‖ ≤ ((p:ℝ)^(24+1:ℕ))^(j+1) := by
    rw [hE]
    exact psiModelKernel _ (ha1 _) (ha2 _) (ha3 _) (ha4 _) p σ
  have hbase (i) : ‖σ (x i)‖ ≤ Real.exp (6 * Real.log p) := by
    have hn : ‖(N:K)‖ = 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] K) N, norm_algebraMap']
      exact Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hN)
    have h₀ : ‖σ (((12*N^4:ℕ):F)*x i)‖ ≤ 1 :=
      Q484.Quant.integral_norm_le_one (IsIntegral.map σ.toIntAlgHom
        (chosenManyGeneratorIntegral e β coord root hroot hcoord w i))
    rw [map_mul,map_natCast,Nat.cast_mul,Nat.cast_pow,norm_mul,norm_mul,norm_pow,hn,
      one_pow,mul_one,Nat.cast_ofNat,← norm_mul] at h₀
    have h' := norm_b₂_div_twelve p _ h₀
    rw [mul_comm (12:K),mul_div_cancel_right₀ _ (by norm_num : (12:K) ≠ 0)] at h'
    have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
    rw [show (6:ℝ) = ((6:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log (zero_lt_one.trans_le hp1)]
    exact h'.trans (pow_le_pow_right₀ hp1 (by decide))
  exact core place v τ hτ E W₀ T₀ h1 h2 h3 h4 h6 hw hflow g₂ hgmove
    x n z₀ c t row col y e u ρ axis 24 hc hkernel hq hscalar ht X₀ Y₀ b jet hx hy hb
    (fun i => by rw [hE]; exact hg i) hz hstart hend hu hr h f k D J₀ bits gain hzright hd hk hgain
    hbase hz₀ hc₀ hclear hd' hj' hb' gen shiftPoly hgen hpoly
#print axioms psiManyRawLiftInitialWide
end Q484.Signed.Direct

