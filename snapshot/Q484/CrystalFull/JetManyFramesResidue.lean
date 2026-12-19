import Q484.CrystalFull.JetManyFramesOpen
import Q484.CrystalFull.JetModelOpenDisk
import Q484.CrystalFull.JetModelGoodAdic
import Q484.CrystalFull.JetModelNonunit
import Q484.CrystalFull.JetModelFiber

namespace Q484.CrystalFull
open MvPowerSeries Matrix Q484.Crystal
variable {σ ι F R : Type*} [CommRing R] [Field F] [CharZero F]
    {K R₀ : Type} [CommRing R₀] [IsDomain R₀] [CharZero R₀] [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [Fintype σ] [Fintype ι]

    {ℓ r : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] R₀] [Algebra ℤ_[ℓ] (traceTransportBall K)]
    [IsAdicComplete (Ideal.span {(ℓ:R₀)}) R₀]
    [IsAdicComplete (Ideal.span {(ℓ:MvPowerSeries (Fin 5) R₀)}) (MvPowerSeries (Fin 5) R₀)]
    [IsAdicComplete (Ideal.span {(ℓ:traceTransportBall K)}) (traceTransportBall K)]
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 5500000 in
theorem jetManyFrames_residue (φ : F →+* K) (i : R →+* K) (hi : ∀ a, ‖i a‖ ≤ 1)
    {ρ N : ℝ} (hr : 0 < ρ) (hr' : ρ < 1)
    {k : Type*} [Field k] [Finite k] (π : R₀ →+* k)
    (ker : RingHom.ker π = Ideal.span {(ℓ:R₀)}) (card : Nat.card k = ℓ^r)
    (f : R₀ →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (inj : Function.Injective f)
    (hπ : ‖(ℓ:K)‖ = 1/(ℓ:ℝ))
    (L : WeierstrassCurve R₀)
    (c d : Fin 5 → R) (C D : Fin 5 → F)
    [((jetModelFive c d).map (Polynomial.evalRingHom 0)).IsElliptic]
    (eqC : φ ∘ C = i ∘ c) (eqD : φ ∘ D = i ∘ d)
    (close : ∀ k, ‖i (c k) - f (jetModelCoeffs L k)‖ < 1)
    :
    let hq := (jetModelResidue π ker card).1
    let hpow := (jetModelResidue π ker card).2
    let hu := jetModelSeriesNonunit (Fin 5) (jetModelNonunit f hf hπ)
    let hball := jetModelBallNonunit hπ
    letI := jetModelFive_good_adic i hi f hf hq hpow (jetModelPrime ℓ) hπ L c d close
    let J := jetModelFive c d
    let A := (jetModelFive C D).c₄ * Polynomial.C (12:F)⁻¹
    let B := (jetModelFive C D).c₆ * Polynomial.C (216:F)⁻¹
    let a := fun k => i (c k) - f (jetModelCoeffs L k)
    let v := fun k => i (d k)
    let b₂ := Polynomial.aeval (PowerSeries.X : PowerSeries R) J.b₂
    let a₁ := Polynomial.aeval (PowerSeries.X : PowerSeries R) J.a₁
    let a₃ := Polynomial.aeval (PowerSeries.X : PowerSeries R) J.a₃
    let rel := trace_transport_power_related (jetModelUniversal L) r hq hpow
    let D := (rel.matrix hu).map constantCoeff
    let q := ℓ^r
    let M := fun i : (Fin 5) => (traceCompleteConnection (jetModelUniversal L) hu
      ((pderiv i : Derivation R₀ (MvPowerSeries (Fin 5) R₀) (MvPowerSeries (Fin 5) R₀)).restrictScalars ℤ_[ℓ])).map
        (MvPowerSeries.map f)

    ∃ h : (A^3-27*B^2).eval 0 ≠ 0,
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
      (W.map (traceTransportValue (a+φ u•v)) * traceGauge (e b₂/12))) := by
  intro hq hpow hu hball
  letI := jetModelFive_good_adic i hi f hf hq hpow (jetModelPrime ℓ) hπ L c d close
  exact jetManyFrames_open (σ:=σ) (N:=N) φ i hi hr hr' (jetModelPrime ℓ) hq hpow
    (jetModelNonunit f hf hπ) hu hball f hf inj (jetModelPrime ℓ) hπ L c d C D eqC eqD close

end Q484.CrystalFull
