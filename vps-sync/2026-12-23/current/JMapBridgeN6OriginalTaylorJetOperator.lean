import JMapBridgeN6PaperSimultaneousThreshold
import JMapBridgeN6TaylorRoundedChartOperator
import JMapBridgeN6PolynomialExponentialSeries
import JMapBridgeN6JetSeriesMul

namespace Q484.PackSeven
open Filter Q484.Scales Q484.Height Q484.PositiveSection MvPolynomial
open Q484.Arch Q484.Smooth
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/- N6Jet 回接 TeX 868。scale、d、n、K 与 H、L、T、h、J 待由原尺度和
   指数大小、截面增长、目标精度、半径损失、阶数替换，实际五界须逐项证明。
   C、w、σ、ρ、i 和 S、Z、Y 须来自原生成元、嵌入、截面与两个指数的次数控制。
   q 在选择 W 前固定。W、rad 与图坐标界由同一几何图提供，A、f 和三个边界
   不等式回接原截面近似。a 须为 f 的实际级数，所得 a₀ 仍须与原 jet 识别。
   原件到位后应在同一 j、同一半径下实例化并复验。 -/
theorem n6OriginalTaylorJetOperator {m aux : ℕ → ℕ} (scale : PaperScale m aux)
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
        (∀ r (x : Fin n → ℂ), (∀ k, ‖x k‖ = 1) → ∀ l, ‖chart r x l‖ ≤ R^w) →
      ∀ r : ι, 0 < rad → rad ≤ 1 → 1/rad ≤ 2^(h j) →
      ∀ (A : ℝ), 0 ≤ A →
      let s := fun x => eval (chart r x) (S r)
      let z := fun x => eval (chart r x) (Z r)
      let y := fun x => eval (chart r x) (Y r)
      ∀ (f : (Fin n → ℂ) → ℂ) (a : (Fin n → ℕ) → ℂ),
        (∀ x, (∀ k, ‖x k‖ = 1) → ‖z x‖ + ‖y x‖ ≤ (H j:ℝ)*Real.log 2) →
        (∀ x, (∀ k, ‖x k‖ = 1) → A + 4*‖f x‖ ≤ (2:ℝ)^(L j)) →
        (∀ x, (∀ k, ‖x k‖ = 1) → ‖s x - f x‖ ≤ A*(1/2:ℝ)^M) →
        let orig := fun x => f x * Complex.exp (z x + y x)
        N6JetRadiusSeries rad a f →
        ∃ a₀ : (Fin n → ℕ) → ℂ, N6JetRadiusSeries rad a₀ orig ∧
        let S := jetIndices n (J j)
        let aQ := fun j : Fin n → ℕ =>
          (bind₁ (W r) (MvPolynomial.map ρ (q r))).coeff (Finsupp.equivFunOnFinite.symm j)
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S a₀) -
          Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S aQ)‖ ≤
          (2:ℝ)^(-(T j:ℤ)) := by
  filter_upwards [n6PaperSimultaneousThreshold scale d n hn K hK H L T h J bH bL bT bProd bJ,
    n6TaylorRoundedChartOperator scale C w d σ] with j budget hOperator
  intro R M D b
  obtain ⟨hH,hLH,hjet⟩ := budget
  obtain ⟨lo,hi,loss,rounding⟩ := hOperator
  refine ⟨lo,hi,loss,?_⟩
  intro F idx inst ρ i hi' S Z Y hS hZY P
  obtain ⟨degree,q,hq,op⟩ := rounding ρ i hi' S Z Y hS hZY
  refine ⟨degree,q,hq,?_⟩
  intro W rad chart hchart r hr hr' hh A hA s z y f a hzy hsize hs orig ha
  obtain ⟨aExp,hExp⟩ := n6ChartPolynomialExponentialSeries (W r) (Z r) (Y r) rad
  let a₀ := fun k : Fin n → ℕ => ∑' ij : (Fin n → ℕ) × (Fin n → ℕ),
    if ij.1 + ij.2 = k then a ij.1 * aExp ij.2 else 0
  have hOrig : N6JetRadiusSeries rad a₀ orig := n6JetSeriesMul ha hExp
  refine ⟨a₀,hOrig,?_⟩
  exact op n (J j) (h j) (T j) hn hjet W rad hchart r hr hr' hh
    (H j) (L j) A hA hH hLH f a₀ hzy hsize hs hOrig

#print axioms n6OriginalTaylorJetOperator
end Q484.PackSeven
