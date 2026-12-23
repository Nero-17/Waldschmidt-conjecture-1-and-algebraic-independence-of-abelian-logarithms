import JMapBridgeN6TaylorHalfBudget
import JMapBridgeN6JetThreeBoundaryFromSeries
import JMapBridgeN6RoundedFamilyOnTori

namespace Q484.PackSeven
open Filter Q484.Scales Q484.Height Q484.PositiveSection MvPolynomial

open Q484.Arch Q484.Smooth
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/- N6Jet 在 TeX 868 的 jet 算子估计处调用 n6PaperRoundedJetOperator。
   将 N6Taylor 的同族原图多项式与次数界代入 P,hP，先取得统一的 q 和 b。
   再以 N6Den 的图坐标和管外增长界给 Z,hZ,H,L,A、截面比值及误差，
   用原图多项式恒等式给 identify；在同一半径验证四个级数表示。
   jetIndices 的实际维数、阶数、半径损失及目标精度须由原尺度预算给出。 -/
theorem n6PaperRoundedJetOperator {m aux : ℕ → ℕ} (h : PaperScale m aux)
    (C w d : ℕ) (σ : Type*) [Fintype σ] :
    ∀ᶠ j in atTop,
      let R := smoothR (m j)
      let M := ⌈(m j:ℝ)*R^(d+1)⌉₊
      let D := C*(M+1)
      let b := familyBits (m j) M
      D*(Fintype.card σ+w*⌈Real.logb 2 R⌉₊)+1+M/2+1 ≤ b ∧
      (b:ℝ) ≤ (m j:ℝ)*R^(d+3) ∧
      2/(2:ℝ)^b * (((D:ℝ)+1)^Fintype.card σ * (R^w)^D) ≤ (1/2:ℝ)^(M/2+1) ∧
      ∀ {F ι : Type*} [Field F] (ρ : F →+* ℂ) (i : F), ρ i = Complex.I →
      ∀ P : ι → MvPolynomial σ ℂ, (∀ r, (P r).totalDegree ≤ D) →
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
      let B := M/2
      let poly := fun u : ℂ => ∑ k ∈ Finset.range M, u ^ k / (k.factorial : ℂ)
      ∀ (n J h T : ℕ), 0 < n → T + n * Nat.clog 2 (J+n) + h*J + 2 ≤ B →
      ∀ Z : ι → (Fin n → ℂ) → σ → ℂ,
        (∀ r (x : Fin n → ℂ), (∀ k, ‖x k‖ = 1) → ∀ l, ‖Z r x l‖ ≤ R^w) →
      ∀ (r : ι) (rad : ℝ), 0 < rad → rad ≤ 1 → 1/rad ≤ 2^h →
      ∀ (H L : ℕ) (A : ℝ), 0 ≤ A → 8*H ≤ M → 2*(L+H) ≤ M →
      ∀ (z y s f : (Fin n → ℂ) → ℂ) (a₀ a₁ a₂ a₃ : (Fin n → ℕ) → ℂ),
        (∀ x, (∀ k, ‖x k‖ = 1) → ‖z x‖ + ‖y x‖ ≤ (H:ℝ)*Real.log 2) →
        (∀ x, (∀ k, ‖x k‖ = 1) → A + 4*‖f x‖ ≤ (2:ℝ)^L) →
        (∀ x, (∀ k, ‖x k‖ = 1) → ‖s x - f x‖ ≤ A*(1/2:ℝ)^M) →
        let orig := fun x => f x * Complex.exp (z x + y x)
        let trunc := fun x => s x * (poly (z x) * poly (y x))
        let reprP := fun x => eval (Z r x) (P r)
        let reprQ := fun x => eval (Z r x) (MvPolynomial.map ρ (q r))
        (∀ x, (∀ k, ‖x k‖ = 1) → trunc x = reprP x) →
        N6JetRadiusSeries rad a₀ orig → N6JetRadiusSeries rad a₁ trunc →
        N6JetRadiusSeries rad a₂ reprP → N6JetRadiusSeries rad a₃ reprQ →
        let S := jetIndices n J
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S a₀) -
          Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S a₃)‖ ≤
          (2:ℝ)^(-(T:ℤ)) := by
  filter_upwards [n6RoundedFamilyOnTori h C w d σ] with j hj
  intro R M D b
  obtain ⟨lo,hi,loss,rounding⟩ := hj
  refine ⟨lo,hi,loss,?_⟩
  intro F ι inst ρ i hi' P hP
  obtain ⟨q,hq,torus⟩ := rounding ρ i hi' P hP
  refine ⟨q,hq,?_⟩
  intro B poly n J hcost T hn hb Z hZ r rad hr hr' hh H L A hA hH hLH
    z y s f a₀ a₁ a₂ a₃ hzy hsize hs orig trunc reprP reprQ identify ha₀ ha₁ ha₂ ha₃
  refine n6JetThreeBoundaryFromSeries n J hn a₀ a₁ a₂ a₃ orig trunc reprP reprQ
    rad hr hr' hcost B T hh hb ha₀ ha₁ ha₂ ha₃ ?_ ?_ (torus n B le_rfl Z hZ r)
  · intro x hx
    have bound := n6TaylorHalfBudget (m j:ℝ) R ((d+1:ℕ):ℝ)
      (z x) (y x) (s x) (f x) A hA H L
    rw [Real.rpow_natCast] at bound
    rw [zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
    exact (bound (hzy x hx) (hsize x hx) hH hLH (hs x hx)).2.2.1
  · intro x hx
    rw [identify x hx, sub_self, norm_zero]
    positivity

#print axioms n6PaperRoundedJetOperator
end Q484.PackSeven
