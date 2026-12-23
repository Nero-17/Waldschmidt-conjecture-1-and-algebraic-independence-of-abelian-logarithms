import JMapBridgeN6PolynomialRadiusSeries
import JMapBridgeN6PaperRoundedJetOperator
import Mathlib.Algebra.MvPolynomial.Monad

namespace Q484.PackSeven
open Filter Q484.Scales Q484.Height Q484.PositiveSection MvPolynomial
open Q484.Arch Q484.Smooth
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private theorem n6ChartSeries {σ : Type*} {n : ℕ}
    (W : σ → MvPolynomial (Fin n) ℂ) (rad : ℝ) (P : MvPolynomial σ ℂ) :
    N6JetRadiusSeries rad
      (fun j => (bind₁ W P).coeff (Finsupp.equivFunOnFinite.symm j))
      (fun x => eval (fun l => eval (fun k => (rad : ℂ) * x k) (W l)) P) := by
  have hp := n6PolynomialRadiusSeries (bind₁ W P) rad
  refine ⟨hp.1,?_⟩
  intro x hx
  have he : eval (fun k => (rad : ℂ) * x k) (bind₁ W P) =
      eval (fun l => eval (fun k => (rad : ℂ) * x k) (W l)) P :=
    eval₂Hom_bind₁ (RingHom.id ℂ) (fun k => (rad : ℂ) * x k) W P
  simpa only [he] using hp.2 x hx

/- N6Jet, TeX 868. Apply n6ChartRoundedJetSeries to the original Taylor
family P and degree bound before selecting any chart. Supply the actual
polynomial charts W, their common radius and coordinate bound, the section
and growth estimates and the torus identity from the chart calculation.
The original analytic series and the jet dimension and loss budget remain
inputs. The other three series are obtained below for that same q. -/
theorem n6ChartRoundedJetSeries {m aux : ℕ → ℕ} (h : PaperScale m aux)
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
      ∀ (W : ι → σ → MvPolynomial (Fin n) ℂ) (rad : ℝ),
        let Z := fun r (x : Fin n → ℂ) l => eval (fun k => (rad : ℂ) * x k) (W r l)
        (∀ r (x : Fin n → ℂ), (∀ k, ‖x k‖ = 1) → ∀ l, ‖Z r x l‖ ≤ R^w) →
      ∀ r : ι, 0 < rad → rad ≤ 1 → 1/rad ≤ 2^h →
      ∀ (H L : ℕ) (A : ℝ), 0 ≤ A → 8*H ≤ M → 2*(L+H) ≤ M →
      ∀ (z y s f : (Fin n → ℂ) → ℂ) (a₀ : (Fin n → ℕ) → ℂ),
        (∀ x, (∀ k, ‖x k‖ = 1) → ‖z x‖ + ‖y x‖ ≤ (H:ℝ)*Real.log 2) →
        (∀ x, (∀ k, ‖x k‖ = 1) → A + 4*‖f x‖ ≤ (2:ℝ)^L) →
        (∀ x, (∀ k, ‖x k‖ = 1) → ‖s x - f x‖ ≤ A*(1/2:ℝ)^M) →
        let orig := fun x => f x * Complex.exp (z x + y x)
        let trunc := fun x => s x * (poly (z x) * poly (y x))
        (∀ x, (∀ k, ‖x k‖ = 1) → trunc x = eval (Z r x) (P r)) →
        N6JetRadiusSeries rad a₀ orig →
        let S := jetIndices n J
        let aQ := fun j : Fin n → ℕ =>
          (bind₁ (W r) (MvPolynomial.map ρ (q r))).coeff (Finsupp.equivFunOnFinite.symm j)
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S a₀) -
          Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S aQ)‖ ≤
          (2:ℝ)^(-(T:ℤ)) := by
  filter_upwards [n6PaperRoundedJetOperator h C w d σ] with j hj
  intro R M D b
  obtain ⟨lo,hi,loss,rounding⟩ := hj
  refine ⟨lo,hi,loss,?_⟩
  intro F ι inst ρ i hi' P hP
  obtain ⟨q,hq,op⟩ := rounding ρ i hi' P hP
  refine ⟨q,hq,?_⟩
  intro B poly n J hcost T hn hb W rad Z hZ r hr hr' hh H L A hA hH hLH
    z y s f a₀ hzy hsize hs orig trunc identify ha₀ S aQ
  let aP := fun j : Fin n → ℕ =>
    (bind₁ (W r) (P r)).coeff (Finsupp.equivFunOnFinite.symm j)
  have hp : N6JetRadiusSeries rad aP (fun x => eval (Z r x) (P r)) :=
    n6ChartSeries (W r) rad (P r)
  have ht : N6JetRadiusSeries rad aP trunc := by
    refine ⟨hp.1,?_⟩
    intro x hx
    rw [identify x hx]
    exact hp.2 x hx
  exact op n J hcost T hn hb Z hZ r rad hr hr' hh H L A hA hH hLH
    z y s f a₀ aP aP aQ hzy hsize hs identify ha₀ ht hp
    (n6ChartSeries (W r) rad (MvPolynomial.map ρ (q r)))

#print axioms n6ChartRoundedJetSeries
end Q484.PackSeven
