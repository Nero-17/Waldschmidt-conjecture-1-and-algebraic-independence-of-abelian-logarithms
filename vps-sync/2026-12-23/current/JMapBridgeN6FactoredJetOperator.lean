import JMapBridgeN6ChartMassJetOperator
import JMapBridgeN6PolynomialExponentialSeries
import JMapBridgeN6ProductJetIdentification

namespace Q484.PackSeven
open Filter Q484.Scales Q484.Height Q484.PositiveSection MvPolynomial
open Q484.Arch Q484.Smooth
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/- N6Jet 第 868 行对原截面 S、双指数 Z、Y 先选同一舍入族 q，再代入图 W。
回接时由原尺度证明 bH、bL、bT、bProd、bJ，由图表提供 hW、半径损失和
hZYmass，由截面误差与 f 的实际系数提供 hsize、hs、ha。指数级数及乘积
系数识别在此得出，无需另给原乘积的展开。 -/
theorem n6FactoredJetOperator {m aux : ℕ → ℕ} (scale : PaperScale m aux)
    (C w d n : ℕ) (σ : Type*) [Fintype σ] (hn : 0 < n) (K : ℝ) (hK : 0 < K) (H L T h J : ℕ → ℕ)
    (bH : ∀ᶠ j in atTop, (H j : ℝ) ≤ K * m j * smoothR (m j) ^ d)
    (bL : ∀ᶠ j in atTop, (L j : ℝ) ≤ K * m j * smoothR (m j) ^ d)
    (bT : ∀ᶠ j in atTop, (T j : ℝ) ≤ K * m j * smoothR (m j) ^ d)
    (bProd : ∀ᶠ j in atTop, (h j : ℝ) * (J j : ℝ) ≤ K * m j * smoothR (m j) ^ d)
    (bJ : ∀ᶠ j in atTop, (J j : ℝ) ≤ K * m j * smoothR (m j) ^ d) :
    ∀ᶠ j in atTop,
      let R := smoothR (m j)
      let M := ⌈(m j:ℝ)*R^(d+1)⌉₊
      let D := C*(M+1)
      let b := familyBits (m j) M
      D*(Fintype.card σ+w*⌈Real.logb 2 R⌉₊)+1+M/2+1 ≤ b ∧
      (b:ℝ) ≤ (m j:ℝ)*R^(d+3) ∧
      2/(2:ℝ)^b * (((D:ℝ)+1)^Fintype.card σ * (R^w)^D) ≤ (1/2:ℝ)^(M/2+1) ∧
      ∀ {F ι : Type*} [Field F] (ρ : F →+* ℂ) (i : F), ρ i = Complex.I →
      ∀ S Z Y : ι → MvPolynomial σ ℂ, (∀ r, (S r).totalDegree ≤ C) →
      (∀ r, (Z r).totalDegree + (Y r).totalDegree ≤ C) →
      let P := fun r => S r * (expPolynomial (Z r) M * expPolynomial (Y r) M)
      (∀ r, (P r).totalDegree ≤ D) ∧
      ∃ q : ι → MvPolynomial σ F, (∀ r,
        (q r).support ⊆ (P r).support ∧ (q r).totalDegree ≤ (P r).totalDegree ∧
        (∀ e, ∃ a c : ℤ, (2:F)^b * (q r).coeff e = (a:F) + (c:F)*i) ∧
        (∀ e, ‖ρ ((q r).coeff e) - (P r).coeff e‖ ≤ 2/(2:ℝ)^b) ∧
        (∀ τ : F →+* ℂ, (∑ e ∈ (q r).support, ‖τ ((q r).coeff e)‖) ≤
          (∑ e ∈ (P r).support, ‖(P r).coeff e‖) +
            (P r).support.card * (2/(2:ℝ)^b)) ∧
        (∀ W : (σ →₀ ℕ) → ℂ,
          ‖(∑ e ∈ (q r).support, ρ ((q r).coeff e) * W e) -
            ∑ e ∈ (P r).support, (P r).coeff e * W e‖ ≤
              2/(2:ℝ)^b * ∑ e ∈ (P r).support, ‖W e‖) ∧
        ∀ z : σ → ℂ, (∀ l, ‖z l‖ ≤ R^w) →
          ‖eval z (MvPolynomial.map ρ (q r)) - eval z (P r)‖ ≤ (1/2:ℝ)^(M/2+1)) ∧
      ∀ (W : ι → σ → MvPolynomial (Fin n) ℂ) (rad : ℝ),
        let chart := fun r (x : Fin n → ℂ) l => eval (fun k => (rad : ℂ) * x k) (W r l)
        (∀ r l, n6RadialMass (W r l) rad ≤ R^w) →
      ∀ r : ι, 0 < rad → rad ≤ 1 → 1/rad ≤ 2^(h j) →
      ∀ (A : ℝ), 0 ≤ A →
      let s := fun x => eval (chart r x) (S r)
      let z := fun x => eval (chart r x) (Z r)
      let y := fun x => eval (chart r x) (Y r)
      ∀ (f : (Fin n → ℂ) → ℂ) (a : (Fin n → ℕ) → ℂ),
        n6RadialMass (Z r) (R^w) + n6RadialMass (Y r) (R^w) ≤ (H j:ℝ)*Real.log 2 →
        (∀ x, (∀ k, ‖x k‖ = 1) → A + 4*‖f x‖ ≤ (2:ℝ)^(L j)) →
        (∀ x, (∀ k, ‖x k‖ = 1) → ‖s x - f x‖ ≤ A*(1/2:ℝ)^M) →
        N6JetRadiusSeries rad a f →
        let g := fun x => Complex.exp (z x + y x)
        (∃ b : (Fin n → ℕ) → ℂ, N6JetRadiusSeries rad b g) ∧
        ∀ b : (Fin n → ℕ) → ℂ, N6JetRadiusSeries rad b g →
        let S := jetIndices n (J j)
        let aQ := fun j : Fin n → ℕ =>
          (bind₁ (W r) (MvPolynomial.map ρ (q r))).coeff (Finsupp.equivFunOnFinite.symm j)
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S a * jetMulMatrix S b) -
          Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S aQ)‖ ≤
          (2:ℝ)^(-(T j:ℤ)) := by
  filter_upwards [n6ChartMassJetOperator scale C w d n σ hn K hK H L T h J
    bH bL bT bProd bJ] with j run
  intro R M D bits
  obtain ⟨lo,hi,loss,rounding⟩ := run
  refine ⟨lo,hi,loss,?_⟩
  intro F idx inst ρ i hi' S Z Y hS hZY P
  obtain ⟨degree,q,hq,op⟩ := rounding ρ i hi' S Z Y hS hZY
  refine ⟨degree,q,hq,?_⟩
  intro W rad chart hW r hr hr' hh A hA s z y f a hZYmass hsize hs ha g
  obtain ⟨a₀, h₀, bound⟩ := op W rad hW r hr hr' hh A hA f a hZYmass hsize hs ha
  refine ⟨n6ChartPolynomialExponentialSeries (W r) (Z r) (Y r) rad, ?_⟩
  intro b hb indices aQ
  have mat := (n6ProductJetIdentification hr ha hb h₀ (fun _ _ => rfl)).2 (J j)
  have eq : jetMulMatrix indices a₀ = jetMulMatrix indices a * jetMulMatrix indices b := mat
  rw [← eq]
  exact bound

end Q484.PackSeven
