import Q484.CrystalFull.JetModelSharedFrames
import Q484.CrystalFull.JetManyFramesForty
namespace Q484.CrystalFull
open MvPowerSeries Matrix Q484.Crystal Q484.Smooth
variable {σ ι : Type*} {F : Type} [Field F] [CharZero F]
    {K R₀ : Type} [CommRing R₀] [IsDomain R₀] [CharZero R₀] [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [Fintype σ] [Fintype ι]

    {ℓ r : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] R₀] [Algebra ℤ_[ℓ] (traceTransportBall K)]
    [IsAdicComplete (Ideal.span {(ℓ:R₀)}) R₀]
    [IsAdicComplete (Ideal.span {(ℓ:MvPowerSeries (Fin 5) R₀)}) (MvPowerSeries (Fin 5) R₀)]
    [IsAdicComplete (Ideal.span {(ℓ:traceTransportBall K)}) (traceTransportBall K)]
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 5500000 in
open scoped Classical in
theorem jetModelSharedForty [IsAlgClosed K] [Algebra K ℂ] {X : Type*} [Fintype X] [Nonempty X] [NumberField F] (φ : F →+* K)
    (slot : ι → X) (ξi ξ₀ ξstar : ι → σ → Fin 2 → K)
    {k : Type*} [Field k] [Finite k] (π : R₀ →+* k)
    (ker : RingHom.ker π = Ideal.span {(ℓ:R₀)}) (card : Nat.card k = ℓ^r)
    (f : R₀ →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (inj : Function.Injective f)
    (hπ : ‖(ℓ:K)‖ = 1/(ℓ:ℝ))
    (L : WeierstrassCurve R₀)
    (E₀ : WeierstrassCurve F) (E : X → WeierstrassCurve F)
    (periods : let W := (E₀.map φ).toAffine
      ∃ (exp : ℂ →+ ((W.baseChange K).baseChange ℂ).Point) (Λ : ℤ × ℤ →+ ℂ),
        Function.Surjective exp ∧ Function.Injective Λ ∧ ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
    (hΔ : ‖φ E₀.Δ‖ = 1)
    (h₀ : ∀ k, ‖φ (jetModelCoeffs E₀ k)‖ ≤ 1)
    (near : ∀ t k, ‖φ (jetModelCoeffs (E t) k) - φ (jetModelCoeffs E₀ k)‖ < 1)
    (refClose : ∀ k, ‖φ (jetModelCoeffs E₀ k) - f (jetModelCoeffs L k)‖ < 1) :
    let N := max (max ‖ξi‖ ‖ξ₀‖) ‖ξstar‖
    let i := (traceTransportBall K).subtype
    let C := jetModelCoeffs E₀
    ∃ u : F, u ≠ 0 ∧ ∃ ρ : ℝ, ‖φ u‖ < ρ ∧ ρ < 1 ∧
    ∃ (c : Fin 5 → traceTransportBall K) (dir : X → Fin 5 → traceTransportBall K),
    (φ ∘ C = i ∘ c) ∧
    let D := fun t => jetModelSlope E₀ (E t) u
    let A := fun t => (jetModelFive C (D t)).c₄ * Polynomial.C (12:F)⁻¹
    let B := fun t => (jetModelFive C (D t)).c₆ * Polynomial.C (216:F)⁻¹
    ∃ h : ∀ s, (A s^3-27*B s^2).eval 0 ≠ 0,
    ∃ U : X → F → (PowerSeries (traceTransportBall K) →+* K) → Matrix (Fin 2) (Fin 2) K,
    (∀ t : X,
    let E := E t
    let d := dir t
    let D := jetModelSlope E₀ E u
    (φ ∘ D = i ∘ d) ∧
      (jetModelFive C D).map (Polynomial.evalRingHom 0) = E₀ ∧
      (jetModelFive C D).map (Polynomial.evalRingHom u) = E ∧
    let hq := (jetModelResidue π ker card).1
    let hpow := (jetModelResidue π ker card).2
    let hu := jetModelSeriesNonunit (Fin 5) (jetModelNonunit f hf hπ)
    let hball := jetModelBallNonunit hπ
    ∃ good : L.IsElliptic,
    letI := good

    let J := jetModelFive c d
    let A := (jetModelFive C D).c₄ * Polynomial.C (12:F)⁻¹
    let B := (jetModelFive C D).c₆ * Polynomial.C (216:F)⁻¹
    let a := fun k => i (c k) - f (jetModelCoeffs L k)
    let v := fun k => i (d k)
    let b₂ := Polynomial.aeval (PowerSeries.X : PowerSeries (traceTransportBall K)) J.b₂
    let a₁ := Polynomial.aeval (PowerSeries.X : PowerSeries (traceTransportBall K)) J.a₁
    let a₃ := Polynomial.aeval (PowerSeries.X : PowerSeries (traceTransportBall K)) J.a₃
    let rel := trace_transport_power_related (jetModelUniversal L) r hq hpow
    let D := (rel.matrix hu).map constantCoeff
    let q := ℓ^r
    let M := fun i : (Fin 5) => (traceCompleteConnection (jetModelUniversal L) hu
      ((pderiv i : Derivation R₀ (MvPowerSeries (Fin 5) R₀) (MvPowerSeries (Fin 5) R₀)).restrictScalars ℤ_[ℓ])).map
        (MvPowerSeries.map f)

    ∃ h : (A^3-27*B^2).eval 0 ≠ 0,
    IsUnit (J.Δ.eval 0) ∧ (A^3-27*B^2).map φ = J.Δ.map i ∧
    Polynomial.C (12:K) * A.map φ = J.c₄.map i ∧
    ∃ V₀ : Matrix (Fin 2) (Fin 2) K, (∀ i j, ‖V₀ i j‖ ≤ 1) ∧
      V₀ * D.map f = (q:K) • 1 ∧
    ∃ P W : Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 5) K),
    P.map constantCoeff = 1 ∧ W.map constantCoeff = 1 ∧ P * W = 1 ∧ W * P = 1 ∧
    (∀ t, P.map (pderiv t) = M t * P) ∧
      (∀ (t : (Fin 5) → K) (ht : ∀ i, ‖t i‖ < 1),
      (P.map (traceTransportValue t)).det = 1 ∧
      P.map (traceTransportValue t) * W.map (traceTransportValue t) = 1 ∧
      W.map (traceTransportValue t) * P.map (traceTransportValue t) = 1 ∧
      ∃ N : ℕ, ∃ l : TraceFrobRelated ℓ (r*N) ((jetModelUniversal L).map (traceIntegralEval f hf t ht))
        ((jetModelUniversal L).map (traceIntegralConstant f hf)),
        ((q:K)⁻¹ • V₀)^N * (l.matrix hball).map (traceTransportBall K).subtype =
          W.map (traceTransportValue t)) ∧
    U t = (fun u e =>
      traceGauge (-(i (PowerSeries.constantCoeff b₂)/12)) *
      P.map (traceTransportValue a) *
      (W.map (traceTransportValue (a+φ u•v)) * traceGauge (e b₂/12))) ∧
    JetModelAlgebraicLayer (σ:=σ) (I:=ι) φ (traceTransportBall K) ℓ c d C (jetModelSlope E₀ E u) ρ (ℓ:ℝ) N a v P W) ∧
    let r := fun s => jetStandardBase (σ := σ) φ (A s) (B s) (h s)
    ∃ E : ℕ, ∀ (u : F), ‖φ u‖ < ρ →
    ∃ d₀ r₀ k : ℕ, ∃ C₀ : ℝ, 0 < d₀ ∧ 0 < r₀ ∧ 0 ≤ C₀ ∧ ∃ e : PowerSeries (traceTransportBall K) →+* K, e PowerSeries.X = φ u ∧
    (∀ s : PowerSeries (traceTransportBall K), HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ u)^n) (e s)) ∧
    ∀ (marked : ι → Bool) (n₀ : ℕ) (l : ι → ℤ) (Ω G : ι → Type*) [∀ j, Field (Ω j)] [∀ j, CharZero (Ω j)] [∀ j, Algebra K (Ω j)] [∀ j, AddCommGroup (G j)]
    (a₁ a₃ b₂ : X → PowerSeries (traceTransportBall K)) (x y b : ι → PowerSeries (traceTransportBall K)) (J : ℕ)
    (d : σ →₀ ℕ) (_hj : d.degree < J) (f : MvPolynomial (ι × Fin 3) F)
    (mark : ∀ j, let z := jetLongNumerator (a₁ (slot j)) (a₃ (slot j)) (b₂ (slot j)) (x j) (y j) (b j); Nonempty (JetMarkedSection K (Ω j) (G j) (jetLongSeries i (z 0))
      (jetLongSeries i (z 1)) (jetLongSeries i (z 2)) (r (slot j)).c (r (slot j)).B (r (slot j)).α (r (slot j)).β)),
    let ξ := jetManySample ξi ξ₀ ξstar marked n₀ l
    let T := jetPointFamily (jetManyLongAt slot (i.comp PowerSeries.constantCoeff) a₁ a₃ b₂ x y b)
      (fun j => φ ((A (slot j)).eval 0)/2) (fun j k => U (slot j) u e *ᵥ ξ j k)
    let S := jetPointFamily (jetManyLongAt slot e a₁ a₃ b₂ x y b)
      (fun j => φ ((A (slot j)).eval u)/2) ξ
    ∀ D b₀ : ℕ, f.totalDegree ≤ D → 0 < b₀ →
    MvPolynomial.C (b₀ : F) * f ∈ jetIntegral _ (integralClosure ℤ F).toSubring →
    ∀ W L P M : ℝ, 0 ≤ W → (ℓ:ℝ) ≤ (2:ℝ)^W → 0 < L → ‖φ u‖ / ρ ≤ (2:ℝ)^(-L) →
    0 ≤ M → jetGaussNorm φ f ≤ M →
    let H := ⌈(W*(E*(D+J+1) : ℕ) + (40*P + Real.logb 2 (max 1 M)))/L⌉₊
    let Q := jetManyTransport slot A B f u H
    let den := r₀^(D+H*k)*(H.factorial*d₀^H*b₀)
    let cost := (H:ℝ)*Real.log ((H:ℝ)+2)+C₀*((D:ℝ)+H)
    0 < den ∧ Real.log den ≤ Real.log b₀ + cost ∧
    Q.totalDegree ≤ D+H*k ∧
    MvPolynomial.C (den : F) * Q ∈ jetIntegral _ (integralClosure ℤ F).toSubring ∧
    (∀ ψ : F →+* ℂ, Real.log (max 1 (simplexMass (MvPolynomial.map ψ (MvPolynomial.C (den : F) * Q)))) ≤
      Real.log b₀ + Real.log (max 1 (simplexMass (MvPolynomial.map ψ f))) + 2*cost) ∧
    ‖coeff d (MvPolynomial.aeval S (MvPolynomial.map φ f)) -
      coeff d (MvPolynomial.aeval T (MvPolynomial.map φ (jetManyTransport slot A B f u H)))‖ ≤
      (2:ℝ)^(-40*P) := by
  trace "stage1"
  intro N i C
  obtain ⟨u,hu,ρ,hr,hr',c,dir,eqC,all⟩ :=
    jetModelSharedFrames (σ:=σ) (ι:=ι) φ N π ker card f hf inj hπ L E₀ E periods hΔ h₀ near refClose
  refine ⟨u,hu,ρ,hr,hr',c,dir,eqC,?_⟩
  intro D A B
  let J := fun t => jetModelFive c (dir t)
  trace "stage2"
  have hh : ∀ t, ∃ (h : (A t^3-27*B t^2).eval 0 ≠ 0)
      (U : F → (PowerSeries (traceTransportBall K) →+* K) → Matrix (Fin 2) (Fin 2) K),
      (IsUnit ((J t).Δ.eval 0) ∧ (A t^3-27*B t^2).map φ = (J t).Δ.map i ∧
      Polynomial.C (12:K) * (A t).map φ = (J t).c₄.map i ∧
      JetManyFrames (σ:=σ) φ (A t) (B t) h i ρ N U) ∧
      (
    let E := E t
    let d := dir t
    let D := jetModelSlope E₀ E u
    (φ ∘ D = i ∘ d) ∧
      (jetModelFive C D).map (Polynomial.evalRingHom 0) = E₀ ∧
      (jetModelFive C D).map (Polynomial.evalRingHom u) = E ∧
    let hq := (jetModelResidue π ker card).1
    let hpow := (jetModelResidue π ker card).2
    let hu := jetModelSeriesNonunit (Fin 5) (jetModelNonunit f hf hπ)
    let hball := jetModelBallNonunit hπ
    ∃ good : L.IsElliptic,
    letI := good

    let J := jetModelFive c d
    let A := (jetModelFive C D).c₄ * Polynomial.C (12:F)⁻¹
    let B := (jetModelFive C D).c₆ * Polynomial.C (216:F)⁻¹
    let a := fun k => i (c k) - f (jetModelCoeffs L k)
    let v := fun k => i (d k)
    let b₂ := Polynomial.aeval (PowerSeries.X : PowerSeries (traceTransportBall K)) J.b₂
    let a₁ := Polynomial.aeval (PowerSeries.X : PowerSeries (traceTransportBall K)) J.a₁
    let a₃ := Polynomial.aeval (PowerSeries.X : PowerSeries (traceTransportBall K)) J.a₃
    let rel := trace_transport_power_related (jetModelUniversal L) r hq hpow
    let D := (rel.matrix hu).map constantCoeff
    let q := ℓ^r
    let M := fun i : (Fin 5) => (traceCompleteConnection (jetModelUniversal L) hu
      ((pderiv i : Derivation R₀ (MvPowerSeries (Fin 5) R₀) (MvPowerSeries (Fin 5) R₀)).restrictScalars ℤ_[ℓ])).map
        (MvPowerSeries.map f)

    ∃ h : (A^3-27*B^2).eval 0 ≠ 0,
    IsUnit (J.Δ.eval 0) ∧ (A^3-27*B^2).map φ = J.Δ.map i ∧
    Polynomial.C (12:K) * A.map φ = J.c₄.map i ∧
    ∃ V₀ : Matrix (Fin 2) (Fin 2) K, (∀ i j, ‖V₀ i j‖ ≤ 1) ∧
      V₀ * D.map f = (q:K) • 1 ∧
    ∃ P W : Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 5) K),
    P.map constantCoeff = 1 ∧ W.map constantCoeff = 1 ∧ P * W = 1 ∧ W * P = 1 ∧
    (∀ t, P.map (pderiv t) = M t * P) ∧
      (∀ (t : (Fin 5) → K) (ht : ∀ i, ‖t i‖ < 1),
      (P.map (traceTransportValue t)).det = 1 ∧
      P.map (traceTransportValue t) * W.map (traceTransportValue t) = 1 ∧
      W.map (traceTransportValue t) * P.map (traceTransportValue t) = 1 ∧
      ∃ N : ℕ, ∃ l : TraceFrobRelated ℓ (r*N) ((jetModelUniversal L).map (traceIntegralEval f hf t ht))
        ((jetModelUniversal L).map (traceIntegralConstant f hf)),
        ((q:K)⁻¹ • V₀)^N * (l.matrix hball).map (traceTransportBall K).subtype =
          W.map (traceTransportValue t)) ∧
    U = (fun u e =>
      traceGauge (-(i (PowerSeries.constantCoeff b₂)/12)) *
      P.map (traceTransportValue a) *
      (W.map (traceTransportValue (a+φ u•v)) * traceGauge (e b₂/12))) ∧
    JetModelAlgebraicLayer (σ:=σ) (I:=ι) φ (traceTransportBall K) ℓ c d C (jetModelSlope E₀ E u) ρ (ℓ:ℝ) N a v P W) := by
    trace "stage3"
    intro t
    obtain ⟨eqD,hc,he,good,h,unit,disc,c4,V,hV,hm,P,W,hP,hW,pw,wp,dp,ev,fr,alg⟩ := all t
    exact ⟨h,_,⟨unit,disc,c4,fr⟩,eqD,hc,he,good,h,unit,disc,c4,V,hV,hm,P,W,hP,hW,pw,wp,dp,ev,rfl,alg⟩
  trace "stage4"
  let h := fun t => (hh t).choose
  let U := fun t => (hh t).choose_spec.choose
  have ok := fun t => (hh t).choose_spec.choose_spec
  refine ⟨h,U,fun t => (ok t).2,?_⟩
  trace "stage5"
  exact jetManyFrames_forty φ slot A B h i (fun x => x.property)
    ((norm_nonneg _).trans_lt hr) hr' (jetModelPrime ℓ)
    (fun t => (J t).Δ) (fun t => (J t).c₄)
    (fun t => (ok t).1.1) (fun t => (ok t).1.2.1) (fun t => (ok t).1.2.2.1)
    ξi ξ₀ ξstar U (fun t => (ok t).1.2.2.2)
end Q484.CrystalFull
