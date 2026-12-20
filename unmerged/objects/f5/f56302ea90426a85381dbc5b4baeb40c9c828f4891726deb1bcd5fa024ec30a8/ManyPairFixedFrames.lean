import Q484.CrystalFull.JetModelSeriesChar
import Q484.CrystalFull.JetModelHorizontalUnique
import Q484.CrystalFull.JetManyFramesResidue
namespace Q484.CrystalFull
open MvPowerSeries Matrix Q484.Crystal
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
theorem manyPairFixedFrames [IsAlgClosed K] [Algebra K ℂ] {X : Type*} [Finite X] (φ : F →+* K)
    (N : ℝ)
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
    (u : F) (hu : u ≠ 0) (ρ : ℝ) (hr : ‖φ u‖ < ρ) (hr' : ρ < 1)
    (hd : ∀ t k, ‖φ (jetModelCoeffs (E t) k) - φ (jetModelCoeffs E₀ k)‖ ≤ ‖φ u‖)
    (refClose : ∀ k, ‖φ (jetModelCoeffs E₀ k) - f (jetModelCoeffs L k)‖ < 1) :
    let i := (traceTransportBall K).subtype
    let C := jetModelCoeffs E₀
    ∃ (c : Fin 5 → traceTransportBall K) (dir : X → Fin 5 → traceTransportBall K),
    (φ ∘ C = i ∘ c) ∧ ∀ t : X,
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
    JetManyFrames (σ:=σ) φ A B h i ρ N (fun u e =>
      traceGauge (-(i (PowerSeries.constantCoeff b₂)/12)) *
      P.map (traceTransportValue a) *
      (W.map (traceTransportValue (a+φ u•v)) * traceGauge (e b₂/12))) ∧
    JetModelAlgebraicLayer (σ:=σ) (I:=ι) φ (traceTransportBall K) ℓ c d C (jetModelSlope E₀ E u) ρ (ℓ:ℝ) N a v P W := by
  intro i C
  have bound (t : X) := jetModelSlope_integral φ E₀ (E t) u hu (hd t)
  let c : Fin 5 → traceTransportBall K := fun k => ⟨_,h₀ k⟩
  let dir : X → Fin 5 → traceTransportBall K := fun t k => ⟨_,bound t k⟩
  have eqC : φ ∘ C = i ∘ c := rfl
  refine ⟨c,dir,eqC,?_⟩
  intro t E' d D'
  have eqD : φ ∘ D' = i ∘ d := rfl
  refine ⟨eqD,jetModelInterpolate_center E₀ E' u,jetModelInterpolate_endpoint E₀ E' u hu,?_⟩
  intro hq hpow hu₀ hball
  have hi : ∀ x, ‖i x‖ ≤ 1 := fun x => x.property
  have close : ∀ k, ‖i (c k) - f (jetModelCoeffs L k)‖ < 1 := by
    intro k
    rw [← show φ (jetModelCoeffs E₀ k) = i (c k) from congrFun eqC k]
    exact refClose k
  letI := jetModelInterpolate_elliptic φ E₀ c d eqC hΔ
  refine ⟨jetModelFive_good_adic i hi f hf hq hpow (jetModelPrime ℓ) hπ L c d close,?_⟩
  intro J A B a v b₂ a₁ a₃ rel D q M
  obtain ⟨h,V₀,hV,hm,P,W,hP,hW,pw,wp,dp,all,tail⟩ := jetModelResidueDisk (σ:=σ) (ι:=ι) (N:=N) φ i hi ((norm_nonneg _).trans_lt hr) hr'
    π ker card f hf inj hπ L c d _ _ eqC eqD close
  obtain ⟨_,unit,disc,c4,_⟩ := jetModelFive_path φ i hi f L c d _ _ eqC eqD close
  refine ⟨h,unit,disc,c4,V₀,hV,hm,P,W,hP,hW,pw,wp,dp,all,?_⟩
  letI := jetModelComplete_henselian K
  have geo := jetModelGeometric (σ:=σ) (I:=ι) φ (traceTransportBall K) (fun _ => Iff.rfl)
    c d _ _ eqC eqD ρ (ℓ:ℝ) N hr' a v P W h tail

  constructor
  · obtain ⟨_,_,_,_,P',W',hP',_,pw',_,dp',_,frames⟩ :=
      jetManyFrames_residue (σ:=σ) (N:=N) φ i hi ((norm_nonneg _).trans_lt hr) hr'
        π ker card f hf inj hπ L c d _ _ eqC eqD close
    have eqP := jetModelHorizontalUnique M P P' (hP.trans hP'.symm) dp dp'
    have eqW : W = W' := by
      calc
        W = W * (P' * W') := by rw [pw',mul_one]
        _ = W' := by rw [← eqP,← mul_assoc,wp,one_mul]
    rw [eqP,eqW]
    exact frames
  · letI := jetModelSeriesChar hπ
    refine jetModelCenterOfPeriods φ (traceTransportBall K) ℓ (fun _ => Iff.rfl)
      (Fact.out : ℓ.Prime) c d _ _ eqC eqD ρ (ℓ:ℝ) N a v P W hr' ?_ geo
    rw [jetModelCenterCurve]
    exact periods
#print axioms manyPairFixedFrames
end Q484.CrystalFull





