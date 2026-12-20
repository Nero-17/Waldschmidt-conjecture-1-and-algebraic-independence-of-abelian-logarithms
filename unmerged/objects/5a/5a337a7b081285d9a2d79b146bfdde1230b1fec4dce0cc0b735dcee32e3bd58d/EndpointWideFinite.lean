import Q484.SignedFull.DirectPsiManyRawLiftGeomWide
open Q484.Upper Q484.Height
open scoped Classical
namespace Q484.Signed.Direct
open Q484.HeightDisk MvPolynomial Q484.Crystal Q484.CrystalFull Q484.HeightGrid
open Q484.Readout Q484.Height.MarkedProjection Q484.Division Q484.Local
open NumberField IsDedekindDomain Filter Q484.Scales
open scoped NumberField
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 4800000
theorem endpointWideInverse {K : Type} [NormedField K] {ι : Type}
    (χ : ι → K) {lower upper : ℝ} (hlower : 0 < lower)
    (h : ∀ i, lower ≤ ‖χ i‖ ∧ ‖χ i‖ ≤ upper) (i : ι) (s : Bool) :
    ‖if s then χ i else (χ i)⁻¹‖ ≤ max upper lower⁻¹ := by
  cases s
  · change ‖(χ i)⁻¹‖ ≤ _
    rw [norm_inv]
    exact le_max_of_le_right ((inv_le_inv₀ (hlower.trans_le (h i).1) hlower).mpr (h i).1)
  · exact le_max_of_le_left (h i).2
#print axioms endpointWideInverse

theorem endpointWideUniform {m Δ : ℕ → ℕ} (scale : PaperScale m Δ) (a : ℕ)
    {α : ℝ} (hα : 0 < α) (p : ℕ) [hp : Fact p.Prime] (bound : ℝ) :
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
    ∀ (fixed : (Fin 2 ⊕ Fin 2) → WeierstrassCurve K₀)
    (hf1 : ∀ i, IsIntegral ℤ (fixed i).a₁)
    (hf2 : ∀ i, IsIntegral ℤ (fixed i).a₂)
    (hf3 : ∀ i, IsIntegral ℤ (fixed i).a₃)
    (hf4 : ∀ i, IsIntegral ℤ (fixed i).a₄)
    (hf6 : ∀ i, IsIntegral ℤ (fixed i).a₆)
    (hleft : ∀ i, g (.inl i) = algebraMap ℚ K₀ ((E i).c₄/12))
    (hright : ∀ j, g (.inr j) = (fixed j).c₄/12)
    {d : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {N : ℕ} [NeZero N] (hN : ¬ p ∣ N)
    {B₀ : PsiAxis I → Type} [∀ i, AddCommGroup (B₀ i)]
    (e : Fin d ≃ Col I (PairIndex I))
    (β : ∀ i, killedBy N (B₀ i) ≃+ ZMod N × ZMod N)
    (coord : ∀ i, B₀ i → Fin 3 → F) (root : ZMod N → F) (hroot : ∀ t, root t ^ N = 1)
    (hcoord : ∀ i (P : B₀ i), N • P = 0 → ∀ r, IsIntegral ℤ (((12*N^4:ℕ):F)*coord i P r))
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
    (Ds : I → PowerSeries K)
    (hs : ∀ i, PowerSeries.map σ (S i) = scalarSeries (Ds i))

    (bounds : ∀ i, ‖y i 0‖ ≤ (p:ℝ)^3 ∧ ‖y i 1‖ ≤ ((p:ℝ)^3)^2 ∧ ‖y i 2‖ ≤ (p:ℝ)^3)
    (V : PairIndex I → K)
    (hv : ∀ j, V j = hValue (initialH (Ds (row j)) (y (row j) 0) (y (row j) 1) (y (row j) 2) (σ (g₂ (.inl (row j)))))
      (z (.inl (.inl (col j,0)))))
    (tor : ∀ j, σ (x (.inr (.inr (j,true)))) *
      NormedSpace.exp (σ (n:F) * σ (x (.inl ())) * z (.inl (.inr j))) * V j = σ (ρ j))
    (chord : ∀ j,
      let a := (σ (c (col j)))⁻¹
      let v := σ (t (col j))
      let q := z (.inl (.inl (col j,0)))
      let X := y (row j) 0
      let Y := y (row j) 1
      let B := y (row j) 2
      let U := jetShift (initialX X Y B (σ (g₂ (.inl (row j))))) q 0
      let W := jetShift (initialY X Y B (σ (g₂ (.inl (row j))))) q 0
      Y^2 - 4*X^3 + 2*(σ (g₂ (.inl (row j)))/2)*X = v^2 - 4*a^3 + 2*(σ (g₂ (.inl (row j)))/2)*a ∧
      X ≠ a ∧ (X-a)^2*(U+X+a)=(Y-v)^2/4 ∧ (X-a)*(W+Y)=(Y-v)*(X-U) ∧
      jetShiftB (initialB X Y B (σ (g₂ (.inl (row j))))) q 0 0 = B - z (.inr (col j)) - (Y-v)/(2*(X-a)))
    {A : Type} (pol : A → MvPolynomial (Unit × P L) F) (idx : A) (k : Fin d → ℕ)
    (D J₀ bits : ℕ) (hvalues : ∀ i, ‖z₀ (.inr i)‖ ≤ bound) (hk : (∑ i, k i) ≤ J₀)
    (φ₀ : F →+* ℂ) (ii : F) (hii : φ₀ ii = Complex.I)
    (hdeg : ∀ a, (pol a).totalDegree ≤ D)
    (hdy : ∀ a j, ∃ x y : ℤ, (2:F)^bits * (pol a).coeff j = (x:F)+(y:F)*ii)
    (hD : (D:ℝ) ≤ m r*smoothR (m r)^(a+7))
    (hj' : (J₀:ℝ) ≤ m r*smoothR (m r)^(a+7))
    (hprice : bits*Real.log 2 ≤ m r*smoothR (m r)^(a+7)),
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
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  obtain ⟨A₁, hA⟩ := pow_unbounded_of_one_lt bound hp1
  filter_upwards [psiManyRawLiftGeomWide scale a hα p A₁] with r core
  intro recv P₀ I F Base _ _ _ _ _ _ _ place _ _ v K _ _ _ _ _ τ hτ σ E W₀ T₀ h1 h2 h3 h4 h6 hw hflow S
  intro K₀ _ _ _ g g₂ fixed hf1 hf2 hf3 hf4 hf6 hleft hright d _ _ N _ hN B₀ _ e β coord root hroot hcoord
  intro shift y₀ w hs hpure x n n₁ hn z₀ z c t row col y u ρ _ L axis hc depth hdepth hleft₀ hsmall
  intro X₀ Y₀ b jet hz hstart hend hu Ds hmap bounds V hv tor chord
  intro A pol idx k D J₀ bits hvalues hk φ₀ ii hii hdeg hdy hD hj hprice
  have hzright : ∀ i, ‖z (.inr i)‖ ≤ (p:ℝ)^A₁ := by
    intro i
    change ‖τ (z₀ (.inr i))‖ ≤ _
    rw [hτ]
    exact (hvalues i).trans hA.le
  exact core place v τ hτ E W₀ T₀ h1 h2 h3 h4 h6 hw hflow g fixed hf1 hf2 hf3 hf4 hf6
    hleft hright hN e β coord root hroot hcoord shift y₀ hs hpure n n₁ hn z₀ c t row col y u ρ
    axis hc depth hdepth hleft₀ hsmall X₀ Y₀ b jet hz hstart hend hu Ds hmap bounds V hv tor chord
    pol idx k D J₀ bits hzright hk φ₀ ii hii 0 le_rfl hdeg hdy hD hj (by rw [zero_add]; exact hprice)
#print axioms endpointWideUniform
end Q484.Signed.Direct



