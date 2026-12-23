import JMapBridgeN6OriginalTaylorJetOperator
import JMapBridgeN6ChartRadialMajorant

namespace Q484.PackSeven
open Filter Q484.Scales Q484.Height Q484.PositiveSection MvPolynomial
open Q484.Arch Q484.Smooth
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/- N6Jet 第 868 行在截断和舍入后调用 n6ChartMassJetOperator。
由原尺度代入 scale、C、w、d、n、σ、K、H、L、T、h、J 并验证五项增长界。
原截面与双指数给 S、Z、Y、次数界和指定嵌入 ρ、i。原图 W 及半径 rad
须给出 hW 和半径损失界，指定 r 的 Z、Y 系数须给出 hZYmass。
由原截面估计代入 A、f、hsize、hs，实际级数给 a、ha，并识别输出 a₀。
在父卡使用同一个 q 和半径复验，勿在选择图后另行舍入。 -/
theorem n6ChartMassJetOperator {m aux : ℕ → ℕ} (scale : PaperScale m aux)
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
        let orig := fun x => f x * Complex.exp (z x + y x)
        N6JetRadiusSeries rad a f →
        ∃ a₀ : (Fin n → ℕ) → ℂ, N6JetRadiusSeries rad a₀ orig ∧
        let S := jetIndices n (J j)
        let aQ := fun j : Fin n → ℕ =>
          (bind₁ (W r) (MvPolynomial.map ρ (q r))).coeff (Finsupp.equivFunOnFinite.symm j)
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S a₀) -
          Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S aQ)‖ ≤
          (2:ℝ)^(-(T j:ℤ)) := by
  filter_upwards [n6OriginalTaylorJetOperator scale C w d n σ hn K hK H L T h J
    bH bL bT bProd bJ] with j run
  intro R M D b
  obtain ⟨lo,hi,loss,rounding⟩ := run
  refine ⟨lo,hi,loss,?_⟩
  intro F idx inst ρ i hi' S Z Y hS hZY P
  obtain ⟨degree,q,hq,op⟩ := rounding ρ i hi' S Z Y hS hZY
  refine ⟨degree,q,hq,?_⟩
  intro W rad chart hW r hr hr' hh A hA s z y f a hZYmass hsize hs orig ha
  have hR : 0 ≤ R := (smoothR_pos (m j)).le
  have major (u : idx) (x : Fin n → ℂ) (hx : ∀ k, ‖x k‖ = 1) :
      (∀ l, ‖chart u x l‖ ≤ R^w) ∧
      ∀ Q : MvPolynomial σ ℂ, ‖eval (chart u x) Q‖ ≤ n6RadialMass Q (R^w) :=
    (n6ChartRadialMajorant (W u) rad hr.le R hR w x (fun k => (hx k).le)).2 (hW u)
  have hchart (u : idx) (x : Fin n → ℂ) (hx : ∀ k, ‖x k‖ = 1) :
      ∀ l, ‖chart u x l‖ ≤ R^w := (major u x hx).1
  have hzy (x : Fin n → ℂ) (hx : ∀ k, ‖x k‖ = 1) :
      ‖z x‖ + ‖y x‖ ≤ (H j:ℝ)*Real.log 2 := by
    have ev := (major r x hx).2
    exact (add_le_add (ev (Z r)) (ev (Y r))).trans hZYmass
  exact op W rad hchart r hr hr' hh A hA f a hzy hsize hs ha

#print axioms n6ChartMassJetOperator
end Q484.PackSeven
