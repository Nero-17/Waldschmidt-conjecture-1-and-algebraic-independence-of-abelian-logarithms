import JMapBridgeN6MarginMeanOperator
import JMapBridgeN6LocalMeanInputs

open MeasureTheory Filter Topology Metric
open scoped NNReal
namespace Q484.PackSeven
open Q484.Scales Q484.Height Q484.PositiveSection MvPolynomial
open Q484.Arch Q484.Smooth Q484.Projection
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

/- N6Jet 在 TeX 856–868 的实际回接。scale、H、L、T、h、J 和幂次常数需用
   真实增长控制代入，S、Z、Y 与嵌入来自同一截面及两指数。q 先于 W 固定。
   n6CoreMeanWitness 在 value、sec、hvalue 与 D₁、V、U 的位置接入原核及其界。
   μ、Gp、Gv 及积分上界须由真实几何密度提供，charts 与连续代表、平凡化等式
   和微分条件需在同一中心和半径辨认。还需代入实际 W、W₀、边界余量、
   截面比值及 f 的展开，并对真实 jet 复验。 -/
theorem n6GeometricMeanOperator {m aux : ℕ → ℕ} (scale : PaperScale m aux)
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
      (∀ x, value sec x = cut x * f x * den x ^ M - v x) →
      ∀ {SpaceY : Type*} [MeasurableSpace SpaceY] (u : X → ℂ)
        (repP repV : X → (Fin g → ℂ) → ℂ)
        (μ : Measure SpaceY) (Gp Gv : SpaceY → ℝ)
        (ip : Integrable Gp μ) (iv : Integrable Gv μ)
        (np : 0 ≤ᵐ[μ] Gp) (nv : 0 ≤ᵐ[μ] Gv)
        (boundU : Real.sqrt (∫ y, Gp y ∂μ) ≤ U)
        (boundV : Real.sqrt (∫ y, Gv y ∂μ) ≤ V)
        (charts : ∀ x, ∃ (A : Set SpaceY) (D : Set (Fin g → ℂ))
          (z : SpaceY → Fin g → ℂ) (τ : (Fin g → ℂ) → SpaceY),
          MeasurableSet A ∧ MeasurableSet D ∧ Measurable z ∧ Measurable τ ∧
          (μ.restrict A).map z = volume.restrict D ∧ (∀ y ∈ A, τ (z y) = y) ∧
          closedBall (center x) (κ / M) ⊆ D ∧
          (∀ᵐ y ∂volume.restrict (closedBall (center x) (κ / M)),
            metric y ^ (2*M) * ‖repP x y‖^2 ≤ Gp (τ y)) ∧
          (∀ᵐ y ∂volume.restrict (closedBall (center x) (κ / M)),
            metric y ^ (2*M) * ‖repV x y‖^2 ≤ Gv (τ y)))
        (metricCont : ∀ x, ContinuousOn metric (closedBall (center x) (κ / M)))
        (cp : ∀ x, Continuous (repP x)) (cv : ∀ x, Continuous (repV x))
        (hden : ∀ x, normH (center x) = ‖den x‖)
        (cutDef : ∀ x, cut x = (n6Cut η normH (center x) : ℂ))
        (hu : ∀ x, ‖u x‖ = metric (center x))
        (hP : ∀ x, repP x (center x) * u x ^ M = cut x * f x * den x ^ M)
        (hS : ∀ x, (repP x (center x) - repV x (center x)) * u x ^ M = value sec x)
        (dP : ∀ x, ∀ y ∈ closedBall (center x) (κ / M),
          2 * η < normH y → DifferentiableAt ℂ (repP x) y)
        (dS : ∀ x, ∀ y ∈ closedBall (center x) (κ / M), DifferentiableAt ℂ (repP x - repV x) y),
      let A := Cmean * (Real.sqrt K₀)⁻¹ * A₀ * (M : ℝ)^g * η⁻¹ * G
      let s := fun x => eval (chart r x) (S r)
      let z := fun x => eval (chart r x) (Z r)
      let y := fun x => eval (chart r x) (Y r)
      ∀ (t : (Fin n → ℂ) → X) (a₀ b₀ : ℕ),
        ∀ (y₀ : X) (δ : ℝ) (W₀ : Fin g → MvPolynomial (Fin n) ℂ),
        0 ≤ δ → 4 * η + (T₀ : ℝ) * δ ≤ ‖den y₀‖ →
        (∀ l, center y₀ l = eval (0 : Fin n → ℂ) (W₀ l)) →
        (∀ x, (∀ i, ‖x i‖ = 1) → ∀ l,
          center (t x) l = eval (fun i => (rad : ℂ) * x i) (W₀ l)) →
        (∀ l, n6RadialMass (W₀ l - MvPolynomial.C (constantCoeff (W₀ l))) rad ≤ δ) →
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
  obtain ⟨Cmean,hC,main⟩ := n6MarginMeanOperator (Sec := Sec)
    scale p q d hpq K hK H L T h J hH hL hT hh hJ C w n σ hn e he hed
    κ hk metric normH L₀ T₀ hm hl hr center
  refine ⟨Cmean,hC,?_⟩
  filter_upwards [main] with j run
  intro R M D bits
  obtain ⟨lo,hi,loss,rounding⟩ := run
  refine ⟨lo,hi,loss,?_⟩
  intro F idx inst ρ i hi' S Z Y degS hZY P
  obtain ⟨degree,q₀,hq,op⟩ := rounding ρ i hi' S Z Y degS hZY
  refine ⟨degree,q₀,hq,?_⟩
  intro W rad chart hW r hrad hr1 hr2 η value sec den f cut v D₁ V U G A₀ B₀ K₀
    hA₀ hB₀ hG hD₁ hK₀ hD hV hU hvalue SpaceY meas u repP repV
    μ Gp Gv ip iv np nv boundU boundV charts metricCont cp cv hden cutDef hu hP hS dP dS
  have hη : 0 < η := inv_pos.mpr (pow_pos (smoothR_pos (m j)) e)
  obtain ⟨hcut,corr,sectionEst⟩ := n6LocalMeanInputs (M := M) (κ := κ) hη
    metric normH center value sec den f cut v u repP repV U V μ Gp Gv ip iv np nv
    boundU boundV charts metricCont cp cv hden cutDef hvalue hu hP hS dP dS
  exact op W rad hW r hrad hr1 hr2 value sec den f cut v D₁ V U G A₀ B₀ K₀
    hA₀ hB₀ hG hD₁ hK₀ hD hV hU hcut hvalue hden corr sectionEst

#print axioms n6GeometricMeanOperator
end Q484.PackSeven
