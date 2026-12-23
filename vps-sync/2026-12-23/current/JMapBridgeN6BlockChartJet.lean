import JMapBridgeN6MomentCellJet
import JMapBridgeN6BlockMomentInputs
import JMapBridgeN6ChartOverlapInputs
import JMapBridgeN6SampleNearIdentity

open scoped InnerProductSpace
open MeasureTheory Filter Topology Metric
open scoped NNReal
namespace Q484.PackSeven
open Q484.Scales Q484.Height Q484.PositiveSection MvPolynomial
open Q484.Arch Q484.Smooth Q484.Projection
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192

open scoped Classical

/- N6Jet, TeX 854–868. Call n6BlockChartJet at the original scale with the
   actual Dc,Ac and dense core. Supply finite invariant blocks for the same
   sum of Ac i ∘ Dc i and core approximation. Instantiate the cells, charts,
   overlap, local representatives and derivative energies on the original
   Jlp, and supply the row errors for the original sample and lifts.
   The witnesses after corr still require the geometric and analytic data. -/
theorem n6BlockChartJet {m aux : ℕ → ℕ} (scale : PaperScale m aux)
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
      ∀ {I E Hc Uc : Type*} [Fintype I]
        [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [NormedAddCommGroup Hc] [InnerProductSpace ℝ Hc]
        [NormedAddCommGroup Uc] [InnerProductSpace ℝ Uc]
        (Dc Ac : I → E →ₗ[ℝ] E)
        (ιH : PiLp 2 (fun _ : I => E) →ₗᵢ[ℝ] Hc)
        (ιU : E →ₗᵢ[ℝ] Uc)
        [CompleteSpace Hc] [CompleteSpace Uc]
        (comm : ∀ i j u, Dc i (Dc j u) = Dc j (Dc i u))
        (K₀ : ℝ) (hK₀ : 0 < K₀)
        (adj : ∀ i (u v : E), ⟪Dc i u, v⟫_ℝ = ⟪u, Ac i v⟫_ℝ)
        (curvature : ∀ y : I → E, K₀ * (M : ℝ) * (∑ i, ‖y i‖ ^ 2) ≤
          ∑ i, ∑ j, ⟪Dc j (Ac i (y i)) - Ac i (Dc j (y i)), y j⟫_ℝ)
        (denseU : DenseRange ιU)
        {Idx : Type*} (blocks : Idx → Submodule ℝ E)
        (finite : ∀ i, FiniteDimensional ℝ (blocks i))
        (stable : ∀ i, ∀ v ∈ blocks i, (∑ j, (Ac j).comp (Dc j) : E →ₗ[ℝ] E) v ∈ blocks i)
        (approx : ∀ x : E, ∀ ε : ℝ, 0 < ε → ∃ i, ∃ v ∈ blocks i, ‖x - v‖ < ε)
        (μ : Measure X) [IsFiniteMeasure μ] (Jlp : Uc →ₗᵢ[ℝ] Lp ℂ 2 μ)
        (value : Sec →ₗ[ℝ] (X → ℂ))
        {Yc α : Type*} [NormedAddCommGroup Yc] [NormedSpace ℝ Yc] [Fintype α] {k : ℕ}
        (sample : Uc →ₗ[ℝ] (Fin k → ℝ))
        (cells : α → Set X) (meas : ∀ i, MeasurableSet (cells i))
        (cover : ∀ᵐ x ∂μ, ∃ i, x ∈ cells i)
        (coord : α → X → Yc) (base : α → X) (δ : ℝ)
        (B : α → Set X) (hB : ∀ i, MeasurableSet (B i)) (N : ℕ)
        (overlap : ∀ᵐ x ∂μ, (Finset.univ.filter (fun i => x ∈ B i)).card ≤ N)
        (Ccell : ℝ) (hCell : 0 ≤ Ccell) (hδ : 0 ≤ δ)
        (strict : δ ^ 2 * (Ccell * (N : ℝ)) < 1)
        (radius : ∀ i, ∀ x ∈ cells i, dist (coord i x) (coord i (base i)) ≤ δ)
        (domains : α → Set Yc) (conv : ∀ i, Convex ℝ (domains i))
        (hp : ∀ i, coord i (base i) ∈ domains i)
        (maps : ∀ i, Set.MapsTo (coord i) (cells i) (domains i))
        (localData : ∀ u ∈ (Submodule.span ℝ
          (Set.range fun p : I × E => ιU (Ac p.1 p.2)))ᗮ,
          sample u = 0 → ∃ (f : X → ℂ) (g : α → Yc → ℂ) (Kloc : α → ℝ),
          (f =ᵐ[μ] ⇑(Jlp u)) ∧ (∀ i, f (base i) = 0) ∧
          (∀ i, ∀ x ∈ cells i, f x = g i (coord i x)) ∧
          (∀ i, f (base i) = g i (coord i (base i))) ∧
          (∀ i, 0 ≤ Kloc i) ∧
          (∀ i, ∀ y ∈ domains i, DifferentiableAt ℝ (g i) y) ∧
          (∀ i, ∀ y ∈ domains i, ‖fderiv ℝ (g i) y‖ ≤ Kloc i) ∧
          (∀ i, μ.real (cells i) * (Kloc i)^2 ≤
            Ccell * (∫ x in B i, ‖Jlp u x‖^2 ∂μ)))
        (lifts : Fin k → E) (secs : Fin k → Sec)
        (closed : ∀ j i, Dc j (lifts i) = 0)
        (basisRep : ∀ i, n6LpRep Jlp (ιU (lifts i)) (value (secs i)))
        (rows : ∀ i : Fin k, (∑ j : Fin k,
          |sample (ιU (lifts j)) i - (1 : Matrix (Fin k) (Fin k) ℝ) i j|) < 1),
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
  obtain ⟨Cmean,hC,main⟩ := n6MomentCellJet (Sec := Sec)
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
  intro I E Hc Uc _ _ _ _ _ _ _ Dc Ac ιH ιU _ _ comm K₀ hK₀ adj curvature denseU
    Idx blocks finite stable approx μ _ Jlp value Yc α _ _ _ k sample cells meas cover
    coord base δ B hB N overlap Ccell hCell hδ strict radius domains conv hp maps
    localData lifts secs closed basisRep rows
  obtain ⟨gens,gen,growth⟩ := n6BlockMomentInputs ιU denseU
    (∑ i, (Ac i).comp (Dc i) : E →ₗ[ℝ] E) blocks finite stable approx
  have det := n6SampleNearIdentity
    (Matrix.of (fun i j : Fin k => sample (ιU (lifts j)) i)) rows
  refine op W rad hW r hrad hr1 hr2 Dc Ac ιH ιU comm K₀ hK₀ adj curvature denseU
    gens gen growth μ Jlp value sample cells meas cover coord base δ (Ccell * (N : ℝ))
    hδ (mul_nonneg hCell (Nat.cast_nonneg N)) strict radius ?_ lifts secs closed basisRep det
  intro u hu hz
  obtain ⟨f,gLoc,Kloc,rep,zero,agree,atBase,hKloc,diff,bound,energy⟩ := localData u hu hz
  exact n6ChartOverlapInputs μ Jlp cells coord base B hB N overlap u f rep zero
    domains conv hp maps gLoc agree atBase Kloc hKloc diff bound Ccell hCell energy

#print axioms n6BlockChartJet
end Q484.PackSeven
