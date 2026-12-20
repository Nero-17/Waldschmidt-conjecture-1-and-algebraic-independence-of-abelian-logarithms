import Q484.SignedFull.DirectPsiManyRawLiftInitialWide
import Q484.SignedFull.DirectPsiManyRawShift
import Q484.SignedFull.DirectPsiManyShiftPoly
import Q484.SignedFull.DirectPsiManyDepth
import Q484.SignedFull.DirectPsiManyRawGaussian
open Q484.Upper Q484.Height
open scoped Classical
namespace Q484.Signed.Direct
open Q484.HeightDisk MvPolynomial Q484.Crystal Q484.CrystalFull Q484.HeightGrid
open Q484.Readout Q484.Height.MarkedProjection Q484.Division Q484.Local
open NumberField IsDedekindDomain Filter Q484.Scales
open scoped NumberField
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 4800000
theorem psiManyRawLiftShiftWide {m Δ : ℕ → ℕ} (scale : PaperScale m Δ) (a : ℕ)
    {α : ℝ} (hα : 0 < α) (p : ℕ) [hp : Fact p.Prime] (A₁ : ℕ) :
    ∀ᶠ r in atTop,
    let recv := (m r:ℝ)*smoothR (m r)^(a+200)
    let P₀ := precision α (m r) (Δ r)
    ∀ {I F Base : Type} [LinearOrder I] [Fintype I] [Field F] [NumberField F] [Field Base] [NumberField Base]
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
    ∀ {K₀ : Type} [Field K₀] [NumberField K₀] [Algebra K₀ F] (g : PsiAxis I → K₀),
    let g₂ := fun t => algebraMap K₀ F (g t)
    ∀ (hgmove : ∀ i, g₂ (.inl i) = algebraMap ℚ F ((E i).c₄/12))
    {d : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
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
    (shift : Equiv.Perm (Multiplicative (Fin d → ZMod N))) (y₀ : Multiplicative (Fin d → ZMod N)),
    let w := shift y₀
    ∀ (hs : (columnSplit I N (w.toAdd ∘ e.symm)).1.1 = (columnSplit I N (y₀.toAdd ∘ e.symm)).1.1)
    (hpure : (columnSplit I N (w.toAdd ∘ e.symm)).2 = (columnSplit I N (y₀.toAdd ∘ e.symm)).2),
    let x := chosenManyGeneratorPoint e β coord root w
    ∀ (n : ℕ) (n₁ : K₀) (hn : algebraMap K₀ F n₁ = (n:F)) (z₀ : MarkParam I (PairIndex I) → receiveField F p place v), let z := τ ∘ z₀
    ∀ (c t : I → F)
    (row col : (PairIndex I) → I) (y : I → Fin 3 → K)
    (u : I → Fin 3 → F) (ρ : (PairIndex I) → F)
    [Nonempty (MarkParam I (PairIndex I))] {L : PsiAxis I → Type} (axis : Sigma L ≃ (PairIndex I))
    (hc : ∀ i, ‖σ (c i)‖ * (p:ℝ)^6 < 1 ∧ σ (c i) ≠ 0)
    (depth : ℕ) (hdepth : 39 ≤ depth)
    (hleft : ∀ j, ‖z (.inl j)‖ ≤ ((p:ℝ)^depth)⁻¹)
    (hsmall : ∀ i, ‖σ (c i)‖ ≤ ((p:ℝ)^25)⁻¹)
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
    {A : Type} (pol : A → MvPolynomial (Unit × P L) F) (idx : A) (k : Fin d → ℕ)
    (D J₀ bits : ℕ) (hzright : ∀ i, ‖z (.inr i)‖ ≤ (p:ℝ)^A₁) (hk : (∑ i, k i) ≤ J₀)
    (φ₀ : F →+* ℂ) (ii : F) (hii : φ₀ ii = Complex.I)
    (G : ℝ) (hG : 0 ≤ G) (hdeg : ∀ a, (pol a).totalDegree ≤ D)
    (hdy : ∀ a j, ∃ x y : ℤ, (2:F)^bits * (pol a).coeff j = (x:F)+(y:F)*ii)
    (hD : (D:ℝ) ≤ m r*smoothR (m r)^(a+7))
    (hj' : (J₀:ℝ) ≤ m r*smoothR (m r)^(a+7))
    (hprice : G+bits*Real.log 2 ≤ m r*smoothR (m r)^(a+7)),
    let f := pol idx
    let gen := rawPsiManyCoord (chosenManyGeneratorPoint e β coord root y₀) n g₂ c t row col e u
      (fun j s => if s then ρ j else (ρ j)⁻¹) axis
    let xx := fun z : Fin d → ZMod N => chosenManyGeneratorPoint e β coord root (Multiplicative.ofAdd z)
    let T := psiManyChartSeries (fun i => algebraMap ℚ F ((E i).c₄/12)) n row col S axis f
    let W := chosenManyGeneratorField (I:=I) (J:=PairIndex I) (algebraMap K₀ F n₁) g₂
    let poly := fun z => jetCut ((chosenPsiSeries e row col W (xx z) (chosenTotalTerms T)
      (chosenTotalCoeff T) chosenTotalIndex k).layer c) ⌈41*P₀⌉₊
    ‖σ (Q484.Local.letterCoeff f gen k) - eval (τ ∘ z₀) (MvPolynomial.map σ (poly w.toAdd))‖ ≤
      (2:ℝ)^(-40*P₀) ∧ ‖σ (Q484.Local.letterCoeff f gen k)‖ ≤ (2:ℝ)^recv := by
  filter_upwards [psiManyRawLiftInitialWide scale a hα p A₁] with r core
  intro recv P₀ I F Base _ _ _ _ _ _ _ place _ _ v K _ _ _ _ _ τ hτ σ E W₀ T₀ h1 h2 h3 h4 h6 hw hflow S
  intro K₀ _ _ _ g g₂ hgmove d _ _ N _ hN B₀ _ e β coord root hroot hcoord E₁ ha1 ha2 ha3 ha4 hE
  intro shift y₀ w hs hpure x n n₁ hn z₀ z c t row col y u ρ _ L axis hc depth hdepth hleft hsmall
  intro X₀ Y₀ b jet hz hstart hend hu h A pol idx k D J₀ bits hzright hk φ₀ ii hii G hG hdeg hdy hD hj' hprice
  intro f gen xx T W poly
  obtain ⟨hz₀,hc₀,hq,ht⟩ := psiManyFixedDepth p n σ z c depth hdepth hleft hsmall
  obtain ⟨clear,deg,hd',hb'⟩ := psiManyRawGaussian φ₀ ii hii pol D bits G hG hdeg hdy hD hprice
  refine core place v τ hτ E W₀ T₀ h1 h2 h3 h4 h6 hw hflow g₂ hgmove hN e β coord root hroot
    hcoord E₁ ha1 ha2 ha3 ha4 hE w n z₀ c t row col y u ρ axis hc hq ht X₀ Y₀ b jet hz hstart
    hend hu h f k D J₀ bits 1 hzright (deg idx) hk one_pos hz₀ hc₀ (clear idx) hd' hj' hb'
    gen (poly w.toAdd) ?_ ?_
  · exact rawPsiManyCoord_shift e β coord root y₀ w hs hpure n g₂ c t row col u
      (fun j s => if s then ρ j else (ρ j)⁻¹) axis
  · exact psiManyShiftPoly e β coord root shift y₀ row col n₁ n g E S axis f k c _ 1 P₀ hn hgmove
      (psiManyCut P₀).symm
#print axioms psiManyRawLiftShiftWide
end Q484.Signed.Direct

