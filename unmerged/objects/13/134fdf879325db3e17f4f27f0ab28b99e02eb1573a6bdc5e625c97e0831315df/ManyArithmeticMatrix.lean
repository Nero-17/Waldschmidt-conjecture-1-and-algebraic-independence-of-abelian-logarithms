import Q484.JointCrystal.ManyArithmeticMasked
import Q484.Criterion.MaskedExpansion
namespace Q484.JointCrystal
open Q484.Smooth Q484.Tensor Q484.Quant Q484.Scales Filter Q484.Readout Q484.Spectral Q484.Criterion Polynomial Real

set_option maxHeartbeats 4000000 in
theorem many_arithmetic_matrix {m₀ D₀ : ℕ → ℕ} (scale : PaperScale m₀ D₀) {k : ℕ} (hk : 0 < k)
    (e₀ g w₀ : ℕ) :
    ∀ᶠ n in atTop, let m := m₀ n; let U := auxU k m; let r := m^(g+3)
    let budget := (2:ℝ)^(-((U:ℝ)^w₀))
    ∀ {A σ Rows Cols H ι K F V G E₁ : Type} [Fintype H] [Fintype ι] [DecidableEq ι]
      [Fintype Rows] [Fintype Cols] [Fintype G] [Nonempty G] [Nonempty A]
      [Field F] [NumberField F] [Field K] [NumberField K] [Algebra K F] [FiniteDimensional K F] [Algebra K ℂ]
      [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
      (ii : K) (hi : ii^2 = -1) [DecidablePred (pairedProlongation (F := F) K)]
      (places : Finset V) [Nonempty ↥places] (t bits width : ℕ)
      (read : Rows → Cols → E₁ →L[ℂ] ℂ) (samples : V → G → (F →ₐ[ℚ] ℂ) → E₁)
      (lift : V → G → F)
      (conj : ∀ v ∈ places, ∀ i (φ : F →ₐ[K] ℂ) a b,
        read a b (samples v i (conjEmbedding (φ.restrictScalars ℚ))) =
          star (read a b (samples v i (φ.restrictScalars ℚ)))),
    let L := ↥places × G × (F →ₐ[K] ℂ)
    let J := (Fin t → Rows) × (Fin t → Cols)
    let I := Rows × Cols
    let weight := fun k : L => k.2.2 (lift k.1.val k.2.1)
    let coord := fun j : J => fun i => (j.1 i,j.2 i)
    let Y := ∑ v ∈ places, ∑ i, ∑ τ ∈ Finset.univ.filter (pairedProlongation (F := F) K),
      τ (lift v i) • sampleTensorFrob read t (samples v i τ)
    let Paths := StationPath bits ι (ι ⊕ H)
    ∀ (z₀ : σ → ℂ) (word : I → Fin bits → Fin 2) (x y : I → EndIndex bits width)
      (M : L → (Fin bits → Fin 2) → ℕ → Matrix ι ι σ)
      (P : L → (Fin bits → Fin 2) → ℕ → Matrix ι H σ)
      (Q : L → (Fin bits → Fin 2) → ℕ → Matrix H ι σ)
      (R : L → Matrix ι (EndIndex bits width) σ)
      (A₀ : L → Matrix (EndIndex bits width) ι σ)
      (he : ∀ k : L, ∀ j : I, ((A₀ k).map z₀ * gaugeProduct (fun i =>
        (M k (word j) i).map z₀ + (P k (word j) i).map z₀ * (Q k (word j) i).map z₀)
        bits * (R k).map z₀) (y j) (x j) =
        read j.1 j.2 (samples k.1.val k.2.1 (k.2.2.restrictScalars ℚ)))
      {E I₀ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (W : Submodule ℂ E) (Φ : E →L[ℂ] ℂ) (Z : I₀ → E),
    let z := Sum.elim weight z₀
    let d := 1 + t * (2 + 2*bits)
    let mass := (Fintype.card L : ℝ) * (Fintype.card Paths : ℝ)^t


    let B := siteBasis bits width t
    ∀ (legs : J ≃ (∀ i, B i))
    (φ : A → ((∀ i, B i) → ℂ) → ℝ)
    (χ : A → ∀ n : ℕ, ((∀ i, Fin n → B i) → ℂ) → ℝ)
    (mult : ∀ b n U, χ b n (sitePower n U) = (φ b U)^n)
    (sumSites : ∀ b, SiteSum B (PairedIndex r d L) (φ b))
    (powSites : ∀ b (n k : ℕ), SiteSum (fun i => Fin n → B i) (Fin (n*k+1)) (χ b n))
    (D base overhead : ℝ) (hD : 0 < D) (hb : 0 ≤ base)
    (ho : D * (log (Fintype.card (PairedIndex r d L)) / log 2) ≤ overhead)
    (value : (J → ℝ) → ℝ)
    (hv : ∀ z, value z = ⨆ b, D * (log (φ b (fun j => (z (legs.symm j) : ℂ))) / log 2))
    (entry : ℝ)
    (hB : 1 ≤ entry) (hz : ∀ i, ‖z i‖ + 2 / (2:ℝ)^r ≤ entry) (hr : ∀ i, ‖z i‖ ≤ 2^r)
    (rows : Real.sqrt (Fintype.card J) ≤ (2:ℝ)^(U^e₀)) (count : mass ≤ (2:ℝ)^(U^e₀))
    (hentry : entry ≤ (2:ℝ)^(m^g)) (hd : d ≤ U^e₀)
    (hn : ∀ b x, 0 ≤ φ b x)
    (mask : σ → Option Bool) (fixed : ∀ i b, mask i = some b → z₀ i = if b then 1 else 0)
    (i₀ i₁ : σ) (h₀ : mask i₀ = some false) (h₁ : mask i₁ = some true)
    (words : ∀ u i, word (coord (legs.symm u) i) = fun j => u (.inr j) i)
    (start : ∀ u i, x (coord (legs.symm u) i) = u (.inl 0) i)
    (stop : ∀ u i, y (coord (legs.symm u) i) = u (.inl 1) i)
    (build : W ⊓ LinearMap.ker Φ.toLinearMap < W →
      ∀ y : I₀ → E, (∀ i, y i ∈ W) → (∀ i, Φ (y i) = 0) →
      (∀ i, ‖Z i - y i‖ ≤ ((2:ℝ)^(m^4))⁻¹) →
      ∀ b k (w : σ → ℂ), (∀ i c, mask i = some c → w i = if c then 1 else 0) →
      φ b (chainOutput (fun u i => (M k u i).map w + (P k u i).map w * (Q k u i).map w)
        ((R k).map w) ((A₀ k).map w)) ≤ exp (base * log 2 / D)),
    ∃ (support : J → Finset ℤ) (coeff : J → ℤ → ℤ),
      let rounded := fun j => dyadicTrunc (support j) (coeff j) m
      ‖Y - traceVector rounded‖ ≤ budget ∧
      (W ⊓ LinearMap.ker Φ.toLinearMap < W →
      ∀ y : I₀ → E, (∀ i, y i ∈ W) → (∀ i, Φ (y i) = 0) →
      (∀ i, ‖Z i - y i‖ ≤ ((2:ℝ)^(m^4))⁻¹) →
        Nonempty (ModelData J rounded (value rounded) base overhead)) := by
  filter_upwards [many_arithmetic_masked scale hk e₀ g w₀] with n solve
  intro m U r budget A σ Rows Cols H ι K F V G E₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ii hi _ places _ t bits width read samples lift conj L J I weight coord Y Paths
    z₀ word x y M P Q R A₀ he E I₀ _ _ W Φ Z z d mass B legs φ χ mult sumSites powSites
    D base overhead hD hb ho value hv entry hB hz hr rows count hentry hd hn mask fixed i₀ i₁ h₀ h₁ words start stop build
  let M₀ := fun k j => M k (word j)
  let P₀ := fun k j => P k (word j)
  let Q₀ := fun k j => Q k (word j)
  refine solve (ι := ι) ii hi places t bits bits width read samples lift conj z₀
    (fun k j (p : Paths) => A₀ k (y j) (p.1 0))
    (fun k j p => R k (p.1 (Fin.last bits)) (x j))
    (fun k j p (i : Fin bits) => maskLeft (M₀ k j i.rev.val) (P₀ k j i.rev.val) (p.1 i.castSucc) (p.2 i))
    (fun k j p i => maskRight (Q₀ k j i.rev.val) i₀ i₁ (p.2 i) (p.1 i.succ))
    (fun k j => (maskedPathSum M₀ P₀ Q₀ R A₀ x y k j bits mask i₀ i₁ h₀ h₁ z₀ fixed).trans (he k j))
    W Φ Z legs φ χ mult sumSites powSites D base overhead hD hb ho value hv entry hB hz hr
    rows count hentry hd hn mask fixed ?_
  intro proper y₀ hy hΦ near b k f hf
  let w := fun i => f (MvPolynomial.X (Sum.inr i))
  refine ⟨fun u i => (M k u i).map w + (P k u i).map w * (Q k u i).map w,
    (R k).map w,(A₀ k).map w,?_,build proper y₀ hy hΦ near b k w hf⟩
  intro u i
  refine (maskedPathMap M₀ P₀ Q₀ R A₀ x y k (coord (legs.symm u) i) bits mask i₀ i₁ h₀ h₁ f hf).trans ?_
  simp only [M₀,P₀,Q₀,words,start,stop,w]

end Q484.JointCrystal

