import JMapBridgeN6TaylorChartPolynomial
import JMapBridgeN6ChartRoundedJetSeries

namespace Q484.PackSeven
open Filter Q484.Scales Q484.Height Q484.PositiveSection MvPolynomial
open Q484.Arch Q484.Smooth
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/- N6Taylor, TeX 868. At the rounding step instantiate S, Z, Y with the
section representative and both exponential arguments and discharge their
degree bounds from the chart construction. Supply the actual scales, the
Gaussian embedding, polynomial charts W with their radius and coordinate
bounds, the loss budget, growth and section errors and the original analytic
series. The polynomial and the rounding are fixed before choosing W. -/
theorem n6TaylorRoundedChartOperator {m aux : ℕ → ℕ} (h : PaperScale m aux)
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
      let B := M/2
      ∀ (n J h T : ℕ), 0 < n → T + n * Nat.clog 2 (J+n) + h*J + 2 ≤ B →
      ∀ (W : ι → σ → MvPolynomial (Fin n) ℂ) (rad : ℝ),
        let chart := fun r (x : Fin n → ℂ) l => eval (fun k => (rad : ℂ) * x k) (W r l)
        (∀ r (x : Fin n → ℂ), (∀ k, ‖x k‖ = 1) → ∀ l, ‖chart r x l‖ ≤ R^w) →
      ∀ r : ι, 0 < rad → rad ≤ 1 → 1/rad ≤ 2^h →
      ∀ (H L : ℕ) (A : ℝ), 0 ≤ A → 8*H ≤ M → 2*(L+H) ≤ M →
      let s := fun x => eval (chart r x) (S r)
      let z := fun x => eval (chart r x) (Z r)
      let y := fun x => eval (chart r x) (Y r)
      ∀ (f : (Fin n → ℂ) → ℂ) (a₀ : (Fin n → ℕ) → ℂ),
        (∀ x, (∀ k, ‖x k‖ = 1) → ‖z x‖ + ‖y x‖ ≤ (H:ℝ)*Real.log 2) →
        (∀ x, (∀ k, ‖x k‖ = 1) → A + 4*‖f x‖ ≤ (2:ℝ)^L) →
        (∀ x, (∀ k, ‖x k‖ = 1) → ‖s x - f x‖ ≤ A*(1/2:ℝ)^M) →
        let orig := fun x => f x * Complex.exp (z x + y x)
        N6JetRadiusSeries rad a₀ orig →
        let S := jetIndices n J
        let aQ := fun j : Fin n → ℕ =>
          (bind₁ (W r) (MvPolynomial.map ρ (q r))).coeff (Finsupp.equivFunOnFinite.symm j)
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S a₀) -
          Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S aQ)‖ ≤
          (2:ℝ)^(-(T:ℤ)) := by
  filter_upwards [n6ChartRoundedJetSeries h C w d σ] with j hj
  intro R M D b
  obtain ⟨lo,hi,loss,rounding⟩ := hj
  refine ⟨lo,hi,loss,?_⟩
  intro F idx inst ρ i hi' S Z Y hS hZY P
  have degree (r : idx) : (P r).totalDegree ≤ D := by
    calc
      (P r).totalDegree ≤ (S r).totalDegree + M * ((Z r).totalDegree + (Y r).totalDegree) :=
        (n6TaylorChartPolynomial.{_, 0} (S r) (Z r) (Y r) M).1
      _ ≤ C + M * C := Nat.add_le_add (hS r) (Nat.mul_le_mul_left M (hZY r))
      _ = D := by change C + M * C = C * (M + 1); ring
  obtain ⟨q,hq,op⟩ := rounding ρ i hi' P degree
  refine ⟨degree,q,hq,?_⟩
  intro B n J hcost T hn hb W rad chart hchart r hr hr' hh H L A hA hH hLH
    s z y f a₀ hzy hsize hs orig ha₀
  refine op n J hcost T hn hb W rad hchart r hr hr' hh H L A hA hH hLH
    z y s f a₀ hzy hsize hs ?_ ha₀
  intro x _
  exact (n6TaylorChartPolynomial.{_, 0} (S r) (Z r) (Y r) M).2 (chart r) x

#print axioms n6TaylorRoundedChartOperator
end Q484.PackSeven
