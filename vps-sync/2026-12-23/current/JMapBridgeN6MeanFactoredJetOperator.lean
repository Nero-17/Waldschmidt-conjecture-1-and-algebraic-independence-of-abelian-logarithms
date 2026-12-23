import JMapBridgeN6CoeffFactoredOperator
import JMapBridgeN6PaperMeanApproximation
import JMapBridgeN6MeanChartBudget

open MeasureTheory Filter Topology Metric
open scoped NNReal
namespace Q484.PackSeven
open Q484.Scales Q484.Height Q484.PositiveSection MvPolynomial
open Q484.Arch Q484.Smooth Q484.Projection
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

/- N6Jet, TeX 856–868. At the section-to-jet step use the actual frame,
norm, section, correction, cutoff and both integral estimates. Substitute
the chart t, prove outside and ratio for this section, and discharge the
coefficient, growth and dyadic budgets together with the radius series of
f ∘ t. The rounded family is chosen before W and is unchanged on every chart. -/
theorem n6MeanFactoredJetOperator {m aux : ℕ → ℕ} (scale : PaperScale m aux)
    (p q d : ℕ) (hpq : p + q ≤ d) (K : ℝ) (hK : 1 ≤ K) (H L T h J : ℕ → ℕ)
    (hH : ∀ᶠ j in atTop, (H j : ℝ) ≤ K * m j * smoothR (m j) ^ p)
    (hL : ∀ᶠ j in atTop, (L j : ℝ) ≤ K * m j * smoothR (m j) ^ p)
    (hT : ∀ᶠ j in atTop, (T j : ℝ) ≤ K * m j * smoothR (m j) ^ p)
    (hh : ∀ᶠ j in atTop, (h j : ℝ) ≤ K * smoothR (m j) ^ q)
    (hJ : ∀ᶠ j in atTop, (J j : ℝ) ≤ K * m j * smoothR (m j) ^ p)
    (C w n : ℕ) (σ : Type*) [Fintype σ] (hn : 0 < n)
    (e : ℕ) (he : 1 ≤ e) (hed : e ≤ d + 1)
    {g : ℕ} (κ : ℝ) (hk : 0 < κ)
    (metric normH : (Fin g → ℂ) → ℝ) (L₀ T₀ : ℝ≥0)
    (hm : ∀ x, 0 < metric x)
    (hl : LipschitzWith L₀ (fun x => Real.log (metric x)))
    (hr : LipschitzWith T₀ normH)
    {X Sec : Type*} (center : X → (Fin g → ℂ)) :
    ∃ Cmean : ℝ, 0 < Cmean ∧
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
        (∀ r l, ∃ (D₀ N : ℕ) (B : ℝ), 0 ≤ B ∧
          (W r l).totalDegree ≤ D₀ ∧ (W r l).support.card ≤ N ∧
          (∀ e ∈ (W r l).support, ‖(W r l).coeff e‖ ≤ B) ∧
          (N : ℝ) * B ≤ R^w) →
      ∀ r : ι, 0 < rad → rad ≤ 1 → 1/rad ≤ 2^(h j) →
      let η := (R ^ e)⁻¹
      ∀ (value : Sec → X → ℂ) (sec : Sec) (den f cut v : X → ℂ)
        (D₁ V U G A₀ B₀ K₀ : ℝ),
      0 ≤ A₀ → 0 ≤ B₀ → 0 ≤ G → 0 ≤ D₁ → 0 < K₀ →
      D₁ ≤ A₀ * η⁻¹ * (2 * η) ^ M * G →
      V ≤ (Real.sqrt (K₀ * M))⁻¹ * D₁ →
      U ≤ B₀ * G →
      (∀ x, 2 * η ≤ ‖den x‖ → cut x = 1) →
      (∀ x, value sec x = cut x * f x * den x ^ M - v x) →
      (∀ x, normH (center x) = ‖den x‖) →
      (∀ x, 4 * η ≤ ‖den x‖ → ∃ F : (Fin g → ℂ) → ℂ, Continuous F ∧
        (∀ y ∈ closedBall (center x) (κ / M), 2 * η < normH y → DifferentiableAt ℂ F y) ∧
        ‖v x‖ = ‖F (center x)‖ * metric (center x) ^ M ∧
        Real.sqrt (∫ y in closedBall (center x) (κ / M), metric y ^ (2*M) * ‖F y‖^2) ≤ V) →
      (∀ x, ∃ F : (Fin g → ℂ) → ℂ, Continuous F ∧
        (∀ y ∈ closedBall (center x) (κ / M), DifferentiableAt ℂ F y) ∧
        ‖value sec x‖ = ‖F (center x)‖ * metric (center x) ^ M ∧
        Real.sqrt (∫ y in closedBall (center x) (κ / M), metric y ^ (2*M) * ‖F y‖^2) ≤ U + V) →
      let A := Cmean * (Real.sqrt K₀)⁻¹ * A₀ * (M : ℝ)^g * η⁻¹ * G
      let s := fun x => eval (chart r x) (S r)
      let z := fun x => eval (chart r x) (Z r)
      let y := fun x => eval (chart r x) (Y r)
      ∀ (t : (Fin n → ℂ) → X) (a₀ b₀ : ℕ),
        (∀ x, (∀ k, ‖x k‖ = 1) → 4 * η ≤ ‖den (t x)‖) →
        (∀ x, (∀ k, ‖x k‖ = 1) → s x = value sec (t x) / den (t x) ^ M) →
        A ≤ (2:ℝ)^a₀ → n6RadialMass (S r) (R^w) ≤ (2:ℝ)^b₀ →
        max a₀ b₀ + 4 ≤ L j →
        ∀ a : (Fin n → ℕ) → ℂ,
        ∀ (NZ NY : ℕ) (BZ BY : ℝ), 0 ≤ BZ → 0 ≤ BY →
        (Z r).support.card ≤ NZ → (Y r).support.card ≤ NY →
        (∀ e ∈ (Z r).support, ‖(Z r).coeff e‖ ≤ BZ) →
        (∀ e ∈ (Y r).support, ‖(Y r).coeff e‖ ≤ BY) →
        (NZ:ℝ)*BZ*(max 1 (R^w))^(Z r).totalDegree +
          (NY:ℝ)*BY*(max 1 (R^w))^(Y r).totalDegree ≤ (H j:ℝ)*Real.log 2 →
        N6JetRadiusSeries rad a (f ∘ t) →
        let g := fun x => Complex.exp (z x + y x)
        (∃ b : (Fin n → ℕ) → ℂ, N6JetRadiusSeries rad b g) ∧
        ∀ b : (Fin n → ℕ) → ℂ, N6JetRadiusSeries rad b g →
        let S := jetIndices n (J j)
        let aQ := fun j : Fin n → ℕ =>
          (bind₁ (W r) (MvPolynomial.map ρ (q r))).coeff (Finsupp.equivFunOnFinite.symm j)
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S a * jetMulMatrix S b) -
          Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S aQ)‖ ≤
          (2:ℝ)^(-(T j:ℤ)) := by
  obtain ⟨Cmean,hC,mean⟩ := n6PaperMeanApproximation (S := Sec) scale d e he hed
    κ hk metric normH L₀ T₀ hm hl hr center
  refine ⟨Cmean,hC,?_⟩
  filter_upwards [mean,n6CoeffFactoredOperator scale p q d hpq K hK H L T h J
    hH hL hT hh hJ C w n σ hn] with j est run
  intro R M D bits
  obtain ⟨lo,hi,loss,rounding⟩ := run
  refine ⟨lo,hi,loss,?_⟩
  intro F idx inst ρ i hi' S Z Y hS hZY P
  obtain ⟨degree,q₀,hq,op⟩ := rounding ρ i hi' S Z Y hS hZY
  refine ⟨degree,q₀,hq,?_⟩
  intro W rad chart hW r hrad hr1 hr2 η value sec den f cut v D₁ V U G A₀ B₀ K₀
    hA₀ hB₀ hG hD₁ hK₀ hD hV hU hcut hvalue hnorm corr sectionEst
    A s z y t a₀ b₀ outside ratio ha₀ hb₀ gap a NZ NY BZ BY hBZ hBY hNZ hNY
    coeffZ coeffY budget series
  have approx := (est value sec den f cut v D₁ V U G A₀ B₀ K₀ hA₀ hB₀ hG hD₁
    hK₀ hD hV hU hcut hvalue hnorm corr sectionEst).1
  have hR : 0 < R := smoothR_pos (m j)
  have hη : 0 < η := by unfold η; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have hchart (x : Fin n → ℂ) (hx : ∀ k, ‖x k‖ = 1) (l : σ) :
      ‖chart r x l‖ ≤ R^w := by
    obtain ⟨D₀,N,B,hB,hdeg,hN,hcoeff,le⟩ := hW r l
    have point (k : Fin n) : ‖(rad : ℂ) * x k‖ ≤ rad := by
      rw [norm_mul,hx k,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hrad]
    exact (n6EvalRadialMass (W r l) rad (fun k => (rad : ℂ) * x k) point).trans
      ((n6RadialMassChart (W r l) D₀ hdeg rad hrad.le hr1 N B hB hN hcoeff).trans le)
  obtain ⟨size,err⟩ := n6MeanChartBudgetLocal (value sec) den f M (L j) η A hA
    approx t s outside ratio (chart r) (S r) R w a₀ b₀ (fun _ _ => rfl)
    hchart hb₀ ha₀ gap
  exact op W rad hW r hrad hr1 hr2 A hA (f ∘ t) a NZ NY BZ BY hBZ hBY hNZ hNY
    coeffZ coeffY budget size err series

#print axioms n6MeanFactoredJetOperator
end Q484.PackSeven
