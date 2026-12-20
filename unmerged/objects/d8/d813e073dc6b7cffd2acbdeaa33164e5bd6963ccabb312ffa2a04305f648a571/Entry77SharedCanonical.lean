import Q484.Katz.Entry77SharedFrames
import Q484.Crystal.SeriesEvaluation
namespace Q484.Katz
open Q484.CrystalFull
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
theorem entry77SharedCanonical {X : Type*} [Finite X] (φ : F →+* K)
    (N : ℝ)
    {k : Type*} [Field k] [Finite k] (π : R₀ →+* k)
    (ker : RingHom.ker π = Ideal.span {(ℓ:R₀)}) (card : Nat.card k = ℓ^r)
    (f : R₀ →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (inj : Function.Injective f)
    (hπ : ‖(ℓ:K)‖ = 1/(ℓ:ℝ))
    (L : WeierstrassCurve R₀)
    (E₀ : WeierstrassCurve F) (E : X → WeierstrassCurve F)
    (hΔ : ‖φ E₀.Δ‖ = 1)
    (h₀ : ∀ k, ‖φ (jetModelCoeffs E₀ k)‖ ≤ 1)
    (near : ∀ t k, ‖φ (jetModelCoeffs (E t) k) - φ (jetModelCoeffs E₀ k)‖ < 1)
    (H : WeierstrassCurve (traceTransportBall K)) [H.IsElliptic]
    (H' : X → WeierstrassCurve (traceTransportBall K))
    (first : ∀ j, (traceTransportBall K).subtype (jetModelCoeffs H j) = φ (jetModelCoeffs E₀ j))
    (last : ∀ t j, (traceTransportBall K).subtype (jetModelCoeffs (H' t) j) = φ (jetModelCoeffs (E t) j))
    (Bp : X → Matrix (Fin 2) (Fin 2) K)
    (unique : ∀ t (C : Matrix (Fin 2) (Fin 2) K), C.det = 1 ∧ TransportLineIntrinsic H (H' t) C⁻¹ → C = Bp t)
    (refClose : ∀ k, ‖φ (jetModelCoeffs E₀ k) - f (jetModelCoeffs L k)‖ < 1) :
    let i := (traceTransportBall K).subtype
    let C := jetModelCoeffs E₀
    ∃ u : F, u ≠ 0 ∧ ∃ ρ : ℝ, ‖φ u‖ < ρ ∧ ρ < 1 ∧
    ∃ (c : Fin 5 → traceTransportBall K) (dir : X → Fin 5 → traceTransportBall K),
    (φ ∘ C = i ∘ c) ∧ ∀ t : X,
    let E := E t
    let d := dir t
    let D := jetModelSlope E₀ E u
    (φ ∘ D = i ∘ d) ∧
      (jetModelFive C D).map (Polynomial.evalRingHom 0) = E₀ ∧
      (jetModelFive C D).map (Polynomial.evalRingHom u) = E ∧

    let A := (jetModelFive C D).c₄ * Polynomial.C (12:F)⁻¹
    let B := (jetModelFive C D).c₆ * Polynomial.C (216:F)⁻¹
    ∃ h : (A^3-27*B^2).eval 0 ≠ 0,
    ∃ M : F → (PowerSeries (traceTransportBall K) →+* K) → Matrix (Fin 2) (Fin 2) K,
    JetManyFrames (σ:=σ) φ A B h i ρ N M ∧
    ∃ e : PowerSeries (traceTransportBall K) →+* K, e PowerSeries.X = φ u ∧
      (∀ s, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ u)^n) (e s)) ∧ M u e = Bp t := by
  intro i C
  obtain ⟨u,hu,ρ,hr,hr',c,dir,eqC,allDir⟩ :=
    entry77SharedFrames (σ:=σ) φ N π ker card f hf inj hπ L E₀ E hΔ h₀ near refClose
  obtain ⟨e,ex,es⟩ := series_evaluation i (fun a => a.property) (φ u) (hr.trans hr')
  refine ⟨u,hu,ρ,hr,hr',c,dir,eqC,?_⟩
  intro t
  obtain ⟨eqD,hc,he,h,M,frames,ident⟩ := allDir t
  exact ⟨eqD,hc,he,h,M,frames,e,ex,es,unique t _ (ident H (H' t) first (last t) e ex es)⟩
#print axioms entry77SharedCanonical
end Q484.Katz
