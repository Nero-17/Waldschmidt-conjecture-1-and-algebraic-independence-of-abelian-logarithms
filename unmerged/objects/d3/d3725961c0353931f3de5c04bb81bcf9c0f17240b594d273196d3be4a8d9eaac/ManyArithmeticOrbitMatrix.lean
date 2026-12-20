import Q484.JointCrystal.ManyArithmeticOrbit
import Q484.Tensor.EntryRelabel
namespace Q484.JointCrystal
open NumberField IsDedekindDomain Q484.CrystalFull Q484.Crystal Q484.Smooth Q484.Tensor Q484.Quant Q484.Scales Filter Q484.Readout Q484.Spectral Q484.Criterion Polynomial Real

set_option maxHeartbeats 4000000 in
theorem many_arithmetic_orbit_matrix {m₀ D₀ : ℕ → ℕ} (scale : PaperScale m₀ D₀) {k : ℕ} (hk : 0 < k)
    (gridExp a l e g : ℕ) (S : Type) [Fintype S] [DecidableEq S] :
    ∀ᶠ n in atTop, let m := m₀ n; let U := auxU k m; let r := m^(g+3)
    let budget := (2:ℝ)^(-((U:ℝ)^390))
    ∀ {A σ Rows Cols H ι K F E₁ : Type} [Fintype H] [Fintype ι] [DecidableEq ι]
      [Fintype Rows] [Fintype Cols]  [Nonempty A]
      [Field F] [NumberField F] [Field K] [NumberField K] [Algebra K F] [FiniteDimensional K F] [Algebra K ℂ] [IsScalarTower ℚ K F]
      [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
      (ii : K) (hi : ii^2 = -1) [DecidablePred (pairedProlongation (F := F) K)]
      (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
      (place : Ideal (RingOfIntegers K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
      (N t bits width h : ℕ)
      (hK : Module.finrank ℚ K ≤ m ^ a) (hN : N ≤ m ^ l) (hF : Module.finrank K F ≤ N ^ e)
      (hbits : bits ≤ U) (ht : t ≤ U^100) (hgrid : t*((0+1)*(2*h+1))+1 ≤ m^gridExp)
      (hw : width ≤ 2^U) (hι : Fintype.card ι + Fintype.card H ≤ 2^(2*U)),
    let V := Ideal (RingOfIntegers F)
    let G := Option (Letter S) → Fin (t*((0+1)*(2*h+1))+1)
    let places := primesOverFinset place (RingOfIntegers F)
    ∀ [Nonempty ↥places] (read : Rows → Cols → E₁ →L[ℂ] ℂ)
      (Y₀ : V → (F →ₐ[ℚ] ℂ) → Words S h → E₁) (lift : V → G → F)
      (conj : ∀ v ∈ places, ∀ (φ : F →ₐ[K] ℂ) a b w,
        read a b (Y₀ v (conjEmbedding (φ.restrictScalars ℚ)) w) =
          star (read a b (Y₀ v (φ.restrictScalars ℚ) w))),
    let samples := fun v (i : G) => manyWordSum i (Y₀ v)
    let L := ↥places × G × (F →ₐ[K] ℂ)
    let J := (Fin t → Rows) × (Fin t → Cols)
    let I := Rows × Cols
    let weight := fun k : L => k.2.2 (lift k.1.val k.2.1)
    let coord := fun j : J => fun i => (j.1 i,j.2 i)
    let Y := ∑ v ∈ places, ∑ i, ∑ τ ∈ Finset.univ.filter (pairedProlongation (F := F) K),
      τ (lift v i) • sampleTensorFrob read t (samples v i τ)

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



    let B := siteBasis bits width t
    ∀ (legs : J ≃ (∀ i, B i))
    (φ : A → ((∀ i, B i) → ℂ) → ℝ)
    (χ : A → ∀ n : ℕ, ((∀ i, Fin n → B i) → ℂ) → ℝ)
    (mult : ∀ b n U, χ b n (sitePower n U) = (φ b U)^n)
    (sumSites : ∀ b, SiteSum B (PairedIndex r d L) (φ b))
    (powSites : ∀ b (n k : ℕ), SiteSum (fun i => Fin n → B i) (Fin (n*k+1)) (χ b n))
    (D base overhead : ℝ) (hD : 0 < D) (hb : 0 ≤ base)
    (hdu : D ≤ U) (ho : (U:ℝ)^2 ≤ overhead)
    (value : (J → ℝ) → ℝ)
    (hv : ∀ z, value z = ⨆ b, D * (log (φ b (fun j => (z (legs.symm j) : ℂ))) / log 2))
    (entry : ℝ)
    (hB : 1 ≤ entry) (hz : ∀ i, ‖z i‖ + 2 / (2:ℝ)^r ≤ entry) (hr : ∀ i, ‖z i‖ ≤ 2^r)

    (hentry : entry ≤ (2:ℝ)^(m^g))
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
  filter_upwards [many_arithmetic_matrix scale hk 110 g 390,
    many_arithmetic_orbit scale hk gridExp a l e g (Option (Letter S))] with n solve card
  intro m U r budget A σ Rows Cols H ι K F E₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ii hi _ p _ _ place _ _ N t bits width h hK hN hF hbits ht hgrid hw hι V G places _
    read Y₀ lift conj samples L J I weight coord Y z₀ word x y M P Q R A₀ he E I₀ _ _ W Φ Z
    z d B legs φ χ mult sumSites powSites D base overhead hD hb hdu ho value hv entry hB hz hr
    hentry hn mask fixed i₀ i₁ h₀ h₁ words start stop build
  letI : Nonempty (F →ₐ[K] ℂ) := ⟨IsAlgClosed.lift⟩
  letI : Nonempty G := by unfold G; infer_instance
  obtain ⟨_,rows,count,hd,price⟩ := card (F := F) p place N bits t (2*h+1) width D hK hN hF hbits ht hgrid hw hι hD.le hdu
    (by change Nonempty L; unfold L; infer_instance)
  have eq := Fintype.card_congr (legs.trans ((streamEntries bits width t).trans (groupLegs bits width t)).symm)
  rw [← eq] at rows
  exact solve ii hi places t bits width read samples lift
    (fun v hv' i φ a b => many_word_conj (Y₀ v) (read a b) φ i (conj v hv' φ a b))
    z₀ word x y M P Q R A₀ he W Φ Z legs φ χ mult sumSites powSites D base overhead
    hD hb (price.trans ho) value hv entry hB hz hr rows count hentry hd hn mask fixed i₀ i₁ h₀ h₁
    words start stop build

end Q484.JointCrystal




