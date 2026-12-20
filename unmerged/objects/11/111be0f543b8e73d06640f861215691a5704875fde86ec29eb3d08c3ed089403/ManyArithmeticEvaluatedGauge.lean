import Q484.JointCrystal.ManyArithmeticEvaluation
import Q484.JointCrystal.ManyArithmeticGauge
namespace Q484.JointCrystal
open Q484.Smooth Q484.Tensor Q484.Quant Q484.Scales Filter Q484.Readout Q484.Spectral Q484.Criterion Polynomial Real

set_option maxHeartbeats 1600000 in
theorem many_arithmetic_evaluated_gauge {m₀ D₀ : ℕ → ℕ} (scale : PaperScale m₀ D₀) {k : ℕ} (hk : 0 < k)
    (e₀ g : ℕ) :
    ∀ᶠ n in atTop, let m := m₀ n; let U := auxU k m; let r := m^(g+3)
    let budget := (2:ℝ)^(-((U:ℝ)^390))
    ∀ {A σ Rows Cols Paths ι K F V G E₁ : Type} [Fintype Paths] [Fintype ι] [DecidableEq ι]
      [Fintype Rows] [Fintype Cols] [Fintype G] [Nonempty G] [Nonempty A]
      [Field F] [NumberField F] [Field K] [NumberField K] [Algebra K F] [FiniteDimensional K F] [Algebra K ℂ]
      [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
      (ii : K) (hi : ii^2 = -1) [DecidablePred (pairedProlongation (F := F) K)]
      (places : Finset V) [Nonempty ↥places] (t s bits width : ℕ)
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
    ∀ (z₀ : σ → ℂ) (left right : L → I → Paths → σ) (l r₀ : L → I → Paths → Fin s → σ)
      (he : ∀ k : L, ∀ j : I, (∑ p, z₀ (left k j p) * z₀ (right k j p) *
        ∏ i, z₀ (l k j p i) * z₀ (r₀ k j p i)) =
        read j.1 j.2 (samples k.1.val k.2.1 (k.2.2.restrictScalars ℚ)))
      {E I₀ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (W : Submodule ℂ E) (Φ : E →L[ℂ] ℂ) (Z : I₀ → E),
    let z := Sum.elim weight z₀
    let d := 1 + t * (2 + 2*s)
    let mass := (Fintype.card L : ℝ) * (Fintype.card Paths : ℝ)^t

    let T := pathEntry left right l r₀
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
    (build : W ⊓ LinearMap.ker Φ.toLinearMap < W →
      ∀ y : I₀ → E, (∀ i, y i ∈ W) → (∀ i, Φ (y i) = 0) →
      (∀ i, ‖Z i - y i‖ ≤ ((2:ℝ)^(m^4))⁻¹) →
      ∀ b k (f : MvPolynomial (L ⊕ σ) ℤ →+* ℂ),
      ∃ M : (Fin bits → Fin 2) → ℕ → Matrix ι ι ℂ,
      ∃ R : Matrix ι (EndIndex bits width) ℂ, ∃ L₁ : Matrix (EndIndex bits width) ι ℂ,
      (∀ y i, f (T k (coord (legs.symm y) i)) =
        (L₁ * gaugeProduct (M (fun j => y (.inr j) i)) bits * R)
          (y (.inl 1) i) (y (.inl 0) i)) ∧
      φ b (chainOutput M R L₁) ≤ exp (base * log 2 / D)),
    ∃ (support : J → Finset ℤ) (coeff : J → ℤ → ℤ),
      let rounded := fun j => dyadicTrunc (support j) (coeff j) m
      ‖Y - traceVector rounded‖ ≤ budget ∧
      (W ⊓ LinearMap.ker Φ.toLinearMap < W →
      ∀ y : I₀ → E, (∀ i, y i ∈ W) → (∀ i, Φ (y i) = 0) →
      (∀ i, ‖Z i - y i‖ ≤ ((2:ℝ)^(m^4))⁻¹) →
        Nonempty (ModelData J rounded (value rounded) base overhead)) := by
  filter_upwards [many_arithmetic_gauge scale hk e₀ g] with n solve
  intro m U r budget A σ Rows Cols Paths ι K F V G E₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ii hi _ places _ t s bits width read samples lift conj L J I weight coord Y
    z₀ left right l r₀ he E I₀ _ _ W Φ Z z d mass T B legs φ χ mult sumSites powSites
    D base overhead hD hb ho value hv entry hB hz hr rows count hentry hd hn build
  letI : Nonempty (F →ₐ[K] ℂ) := ⟨IsAlgClosed.lift⟩
  letI : Nonempty L := by unfold L; infer_instance
  exact solve W Φ Z t s bits width z left right l r₀ coord legs φ χ mult sumSites powSites
    D base overhead hD hb ho value hv Y entry hB hz hr
    (many_arithmetic_evaluation ii hi places t s read samples lift conj z₀ left right l r₀ he)
    rows count hentry hd hn build

end Q484.JointCrystal


