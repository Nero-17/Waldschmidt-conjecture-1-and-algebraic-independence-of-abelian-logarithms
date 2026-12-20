import Q484.CrystalFull.TransportFiniteMarked
namespace Q484.CrystalFull
open IsLocalRing Q484.Crystal Q484.Height WeierstrassCurve Matrix
variable {F K : Type} [NormedField F] [CharZero F] [IsUltrametricDist F] [CompleteSpace F]
    [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 4500000
set_option maxRecDepth 10000
open scoped Classical in
theorem transportFiniteMarkedPeriods (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    [FiniteDimensional ℚ_[p] F] (H : WeierstrassCurve (traceTransportBall F)) [H.IsElliptic]
    (d : Fin 5 → traceTransportBall F) (φ : F →+* K) (hφ : Isometry φ)
    {M : Type} [Field M] [Algebra F M] [IsAlgClosed M] [Algebra M ℂ]
    (exp : ℂ →+ ((((H.map (traceTransportBall F).subtype).toAffine.baseChange M).baseChange ℂ).Point))
    (Λ : ℤ × ℤ →+ ℂ) (onto : Function.Surjective exp) (inj : Function.Injective Λ)
    (ker : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v) :
    let R := traceTransportBall K
    let i := (traceTransportBall F).subtype
    let j := markedBallMap φ hφ
    let c := j ∘ jetModelCoeffs H
    let d₀ := j ∘ d
    let C := i ∘ jetModelCoeffs H
    let D := i ∘ d
    let J₀ := jetModelFive c d₀
    let A := (jetModelFive C D).c₄ * Polynomial.C (12:F)⁻¹
    let B := (jetModelFive C D).c₆ * Polynomial.C (216:F)⁻¹
    ∃ h : (A^3-27*B^2).eval 0 ≠ 0,
    ∃ L : Matrix (Fin 2) (Fin 2) (PowerSeries F),
    let r := jetStandardBase (σ:=Unit) (RingHom.id F) A B h
    L.map PowerSeries.constantCoeff = 1 ∧
    L.map PowerSeries.derivative = !![r.α,r.β;-r.k,-r.α] * L ∧ L.det = 1 ∧
    ∀ u : F, ‖u‖ < 1 →
    ∃ conv : ∀ i j, L i j ∈ jetConvergent u,
    ∃ back : ∀ i j, L⁻¹ i j ∈ jetConvergent u,
      (jetEndpointMatrix u L conv).det = 1 ∧
      (∀ T, TransportLineEndpoint A B u T ↔ jetEndpointMatrix u L conv = T) ∧
      jetEndpointMatrix u L⁻¹ back = (jetEndpointMatrix u L conv)⁻¹ ∧
      (∀ ξ : Fin 2 → F, jetEndpointMatrix u L conv *ᵥ (jetEndpointMatrix u L⁻¹ back *ᵥ ξ) = ξ) ∧
    ∃ ev : PowerSeries R →+* K, ev PowerSeries.X = φ u ∧
    (∀ s : PowerSeries R, HasSum (fun n : ℕ => R.subtype (PowerSeries.coeff n s) * (φ u)^n) (ev s)) ∧
    TransportMarkedAt φ R p c d₀ C D u ev L h := by
  apply transportFiniteMarked p H d φ hφ
  intro n hn
  exact jetModelPullCount φ (H.map (traceTransportBall F).subtype) exp Λ onto inj ker n
    (fun e => hn (e.symm ▸ dvd_zero p))
#print axioms transportFiniteMarkedPeriods
end Q484.CrystalFull
