import Q484.JointCrystal.ManyArithmeticPath
import Q484.Spectral.PathGauge
namespace Q484.JointCrystal
open Q484.Quant Q484.Scales Filter Q484.Readout Q484.Spectral Q484.Criterion Polynomial Real

set_option maxHeartbeats 1600000 in
theorem many_arithmetic_gauge {m₀ D₀ : ℕ → ℕ} (scale : PaperScale m₀ D₀) {k : ℕ} (hk : 0 < k)
    (e₀ g : ℕ) :
    ∀ᶠ n in atTop, let m := m₀ n; let U := auxU k m; let r := m^(g+3)
    let budget := (2:ℝ)^(-((U:ℝ)^390))
    ∀ {A σ I J L Paths ι : Type} [Fintype Paths] [Fintype ι] [DecidableEq ι]
     [Fintype J] [Fintype L] [Nonempty L] [Nonempty A]
    {E I₀ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (W : Submodule ℂ E) (Φ : E →L[ℂ] ℂ) (Z : I₀ → E)
    (t s bits width : ℕ) (z : L ⊕ σ → ℂ)
    (left right : L → I → Paths → σ) (l r₀ : L → I → Paths → Fin s → σ),
    let d := 1 + t * (2 + 2*s)
    let mass := (Fintype.card L : ℝ) * (Fintype.card Paths : ℝ)^t
    let a : L → MvPolynomial (L ⊕ σ) ℤ := pathWeight σ
    let T := pathEntry left right l r₀
    let B := siteBasis bits width t
    ∀ (coord : J → Fin t → I) (legs : J ≃ (∀ i, B i))
    (φ : A → ((∀ i, B i) → ℂ) → ℝ)
    (χ : A → ∀ n : ℕ, ((∀ i, Fin n → B i) → ℂ) → ℝ)
    (mult : ∀ b n U, χ b n (sitePower n U) = (φ b U)^n)
    (sumSites : ∀ b, SiteSum B (PairedIndex r d L) (φ b))
    (powSites : ∀ b (n k : ℕ), SiteSum (fun i => Fin n → B i) (Fin (n*k+1)) (χ b n))
    (D base overhead : ℝ) (hD : 0 < D) (hb : 0 ≤ base)
    (ho : D * (log (Fintype.card (PairedIndex r d L)) / log 2) ≤ overhead)
    (value : (J → ℝ) → ℝ)
    (hv : ∀ z, value z = ⨆ b, D * (log (φ b (fun j => (z (legs.symm j) : ℂ))) / log 2))
    (Y : EuclideanSpace ℂ J) (entry : ℝ)
    (hB : 1 ≤ entry) (hz : ∀ i, ‖z i‖ + 2 / (2:ℝ)^r ≤ entry) (hr : ∀ i, ‖z i‖ ≤ 2^r)
    (hY : Y = traceVector (fun j =>
      let y := MvPolynomial.eval₂ (Int.castRingHom ℂ) z (networkPower t a T (coord j))
      (y + star y).re))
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
  filter_upwards [many_arithmetic_path scale hk e₀ g] with n solve
  intro m U r budget A σ I J L Paths ι _ _ _ _ _ _ _ E I₀ _ _ W Φ Z t s bits width z left right l r₀
    d mass a T B coord legs φ χ mult sumSites powSites D base overhead hD hb ho value hv Y entry hB hz hr
    hY rows count hentry hd hn build
  refine solve W Φ Z t s z left right l r₀ coord legs φ χ mult sumSites powSites D base overhead hD hb ho
    value hv Y entry hB hz hr hY rows count hentry hd ?_
  intro u v _ digit proper y hy hΦ near
  let f := fun k : Fin (2*r*d+1) => radixEval r digit (radixNode k)
  obtain ⟨p,e,hp,hz₀,hstar,main⟩ := pathGauge_degenerate (ι := ι) D base hD hb φ hn
    (fun y => coord (legs.symm y)) (fun k : Fin (2*r*d+1) × L => fun j => f k.1 (T k.2 j))
    (by
      intro b k
      cases k with
      | inl k => exact build proper y hy hΦ near b k.2 (f k.1)
      | inr k => exact build proper y hy hΦ near b k.2 ((starRingEnd ℂ).comp (f k.1)))
  exact ⟨p,e,hp,hz₀,hstar,main⟩

end Q484.JointCrystal
