import Q484.Katz.Entry77SharedCanonical
import Q484.Katz.Entry77SharedModels
import Q484.Katz.Entry77UnramifiedResidue
import Q484.Katz.Entry77BallInstances
import Q484.Katz.Entry77Residual
namespace Q484.Katz
open IsLocalRing Q484.CrystalFull Q484.Crystal
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 4400000
theorem entry77SharedActual {σ X F K : Type} [Fintype σ] [Finite X] [Field F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] [NormedField K] [CharZero K] [CompleteSpace K]
    [IsUltrametricDist K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [Algebra F K] [IsScalarTower ℚ F K] (N : ℝ)
    (E₀ : WeierstrassCurve F) (E : X → WeierstrassCurve F)
    (H : WeierstrassCurve (traceTransportBall K)) [H.IsElliptic]
    (H' : X → WeierstrassCurve (traceTransportBall K))
    (a : H.map (traceTransportBall K).subtype = E₀.map (algebraMap F K))
    (b : ∀ t, (H' t).map (traceTransportBall K).subtype = (E t).map (algebraMap F K))
    (res : ∀ t, (H' t).map (residue _) = H.map (residue _))
    (Bp : X → Matrix (Fin 2) (Fin 2) K)
    (unique : ∀ t (C : Matrix (Fin 2) (Fin 2) K), C.det = 1 ∧ TransportLineIntrinsic H (H' t) C⁻¹ → C = Bp t) :
    let φ := algebraMap F K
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
  letI := (entry77BallInstances p K).1
  letI := (entry77BallInstances p K).2
  letI : Algebra (ZMod p) (ResidueField (traceTransportBall K)) := ZMod.algebra _ _
  have hp : ‖(p:K)‖ = 1/(p:ℝ) := by
    rw [← map_natCast (algebraMap ℚ_[p] K),norm_algebraMap,norm_one,mul_one]
    simpa [one_div] using (Padic.norm_p (p:=p))
  obtain ⟨hd,h₀,near,first,last⟩ := entry77SharedModels (algebraMap F K) E₀ E H H' a b res
  have alg := entry77Residual p (L:=F) H (fun j => ⟨_,(first j).symm⟩)
  letI := transport_ball_algebra p K
  obtain ⟨S,comp,r,_,_,_,compM,_,_,k,fin,π,_,ker,card,f,hf,inj,_,L,_,_,close⟩ :=
    entry77UnramifiedResidue (p:=p) hp H alg
  letI := comp
  letI := compM
  letI := fin
  exact entry77SharedCanonical (σ:=σ) (algebraMap F K) N π ker card f hf inj hp L E₀ E hd h₀ near H H'
    first last Bp unique (fun j => by rw [← first j]; exact close j)
#print axioms entry77SharedActual
end Q484.Katz
