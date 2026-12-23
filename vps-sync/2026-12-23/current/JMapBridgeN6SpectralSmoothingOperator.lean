import JMapBridgeN6BasisCoreTruncation
import JMapBridgeN6FiniteSmoothingPackage
import JMapBridgeN6SpectrumCoreApproximation
import JMapBridgeN6FiniteZeroModes
import JMapBridgeN6CompactSmoothingOperator
open scoped InnerProductSpace
open MeasureTheory Filter Topology Metric
open scoped NNReal
namespace Q484.PackSeven
open Q484.Scales Q484.Height Q484.PositiveSection MvPolynomial
open Q484.Arch Q484.Smooth Q484.Projection
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192


/- N6Jet 于 TeX 854–868 的 n6CompactSmoothingOperator 调用位使用本定理。
原尺度增长、图、度量、光滑核心、稠密嵌入、伴随、曲率及截面求值仍须取实际数据。
尚未证明实际谱基 B、光滑提升 liftE、谱值 lam 满足 liftEq、eigen、growth，
也未证明实际零模的 zeroRep。对下列指定谱截断的 mixed 和 δ、hδ、decay、bound
只是尚待验证的充分条件，不能由谱增长直接推出。 -/
theorem n6SpectralSmoothingOperator {m aux : ℕ → ℕ} (scale : PaperScale m aux)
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
    {X Sec : Type*} [MeasurableSpace X] [AddCommGroup Sec] [Module ℝ Sec] (center : X → (Fin g → ℂ)) :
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
      ∀ {I E Hc Uc Wc : Type*} [Fintype I]
        [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [NormedAddCommGroup Hc] [InnerProductSpace ℝ Hc]
        [NormedAddCommGroup Uc] [InnerProductSpace ℝ Uc]
        [NormedAddCommGroup Wc] [InnerProductSpace ℝ Wc]
        (Dc Ac : I → E →ₗ[ℝ] E)
        (ιH : PiLp 2 (fun _ : I => E) →ₗᵢ[ℝ] Hc)
        (ιU : E →ₗᵢ[ℝ] Uc)
        (ιW : PiLp 2 (fun _ : I × I => E) →ₗᵢ[ℝ] Wc)

        [CompleteSpace Hc] [CompleteSpace Uc] [CompleteSpace Wc]
        (comm : ∀ i j u, Dc i (Dc j u) = Dc j (Dc i u))
        (K₀ : ℝ) (hK₀ : 0 < K₀)
        (adj : ∀ i (u v : E), ⟪Dc i u, v⟫_ℝ = ⟪u, Ac i v⟫_ℝ)
        (curvature : ∀ y : I → E, K₀ * (M : ℝ) * (∑ i, ‖y i‖ ^ 2) ≤
          ∑ i, ∑ j, ⟪Dc j (Ac i (y i)) - Ac i (Dc j (y i)), y j⟫_ℝ)
        (denseH : DenseRange ιH) (denseU : DenseRange ιU)
        (B : HilbertBasis ℕ ℝ Uc) (liftE : ℕ → E) (lam : ℕ → ℝ)
        (liftEq : ∀ i, ιU (liftE i) = B i)
        (eigen : ∀ n, (∑ i, Ac i (Dc i (liftE n))) = lam n • liftE n)
        (growth : Tendsto lam atTop atTop),
      let trunc := fun (k : ℕ) (x : E) =>
        ∑ i ∈ Finset.range k, B.repr (ιU x) i • liftE i
      let Csm := fun k i x => Dc i (trunc k x) - trunc k (Dc i x)
      ∀ (mixed : ∀ k (v : I → E), (∀ i j, Dc i (v j) = Dc j (v i)) →
          ∀ i j, Csm k i (v j) = Csm k j (v i))
        (δ : ℕ → ℝ) (hδ : ∀ k, 0 ≤ δ k) (decay : Tendsto δ atTop (𝓝 0))
        (bound : ∀ k u i, ‖Csm k i u‖ ≤ δ k * ‖u‖)
        (μ : Measure X) (Jlp : Uc →ₗᵢ[ℝ] Lp ℂ 2 μ) (value : Sec →ₗ[ℝ] (X → ℂ))
        (zeroRep : ∀ n, lam n = 0 → ∃ sec : Sec, n6LpRep Jlp (ιU (liftE n)) (value sec)),
      ∃ corr : Hc →L[ℝ] Uc, corr 0 = 0 ∧
      ∀ (u₀ : E) (G A₀ B₀ : ℝ), 0 ≤ A₀ → 0 ≤ B₀ → 0 ≤ G →
      (∑ i, ‖Dc i u₀‖ ^ 2) ≤ (A₀ * η⁻¹ * (2 * η) ^ M * G) ^ 2 →
      ‖u₀‖ ≤ B₀ * G →
      ∀ den f cut : X → ℂ, n6LpRep Jlp (ιU u₀) (fun x => cut x * f x * den x ^ M) →
      let F₀ := n6CoreForm ιH (fun i => Dc i u₀)
      let v := corr F₀
      let s₀ := ιU u₀ - v
      let U := ‖ιU u₀‖
      let V := ‖v‖
      ∃ (sec : Sec) (vfun : X → ℂ), n6LpRep Jlp s₀ (value sec) ∧ n6LpRep Jlp v vfun ∧
      (∀ x, value sec x = cut x * f x * den x ^ M - vfun x) ∧
      ∀ (u : X → ℂ) (repP repV : X → (Fin g → ℂ) → ℂ)
        (atlas : ∀ x, ∃ (A : Set X) (D : Set (Fin g → ℂ))
            (z : X → Fin g → ℂ) (τ : (Fin g → ℂ) → X),
          MeasurableSet A ∧ MeasurableSet D ∧ Measurable z ∧ Measurable τ ∧
          (μ.restrict A).map z = volume.restrict D ∧ (∀ y ∈ A, τ (z y) = y) ∧
          closedBall (center x) (κ / M) ⊆ D ∧
          (∀ᵐ y ∂volume.restrict (closedBall (center x) (κ / M)),
            metric y ^ M * ‖repP x y‖ = ‖cut (τ y) * f (τ y) * den (τ y) ^ M‖) ∧
          (∀ᵐ y ∂volume.restrict (closedBall (center x) (κ / M)),
            metric y ^ M * ‖repV x y‖ = ‖vfun (τ y)‖))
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
  obtain ⟨Cmean,hC,main⟩ := n6CompactSmoothingOperator (Sec := Sec)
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
  intro W rad chart hW r hrad hr1 hr2 η
  intro I E Hc Uc Wc _ _ _ _ _ _ _ _ _ Dc Ac ιH ιU ιW _ _ _ comm K₀ hK₀ adj
    curvature denseH denseU B liftE lam liftEq eigen growth trunc Csm mixed δ hδ decay
    bound μ Jlp value zeroRep
  obtain ⟨Q, formula, _, fin, symm, contract, limit⟩ :=
    n6BasisCoreTruncation B ιU denseU liftE liftEq
  have hCsm : ∀ k i u, Csm k i u = Dc i (Q k u) - Q k (Dc i u) := by
    intro k i u
    exact congrArg₂ (fun x y : E => Dc i x - y) (formula k u).symm (formula k (Dc i u)).symm
  obtain ⟨Rsm,Tsm,Bsm,repr,boundH,boundU,coreH,coreU,cont,actU,component⟩ :=
    n6FiniteSmoothingPackage Dc ιH ιU ιW denseH denseU Q fin 1 zero_le_one
      (fun k u => by simpa only [one_mul] using contract k u) limit
  have approx := n6SpectrumCoreApproximation Dc Ac ιH ιU adj B liftE lam liftEq eigen growth
  obtain ⟨count,wCore,indices,closed,hdense⟩ :=
    n6FiniteZeroModes Dc Ac ιH ιU adj denseU B liftE lam liftEq eigen growth
  have represented : ∀ i, ∃ sec : Sec, n6LpRep Jlp (ιU (wCore i)) (value sec) := by
    intro i
    obtain ⟨t,ht,ht'⟩ := indices i
    rw [ht']
    exact zeroRep t ht
  choose sections basisRep using represented
  exact op W rad hW r hrad hr1 hr2 Dc Ac ιH ιU ιW comm K₀ hK₀ adj curvature
    denseH denseU Rsm Tsm Bsm repr 1 1 boundH boundU coreH coreU cont Q symm actU
    component Csm hCsm mixed δ hδ decay bound μ Jlp value count sections wCore
    basisRep closed hdense.1 approx

#print axioms n6SpectralSmoothingOperator
end Q484.PackSeven
