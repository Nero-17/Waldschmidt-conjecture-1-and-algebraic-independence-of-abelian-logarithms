import Q484.Katz.Entry77SharedActual
import Q484.Katz.Entry77AtChosen
import Q484.Katz.Entry77AtDifference
import Q484.Katz.Entry77BallInstances
namespace Q484.Katz
open Filter Topology IsLocalRing WeierstrassCurve Q484.Crystal Q484.CrystalFull MvPolynomial
set_option maxHeartbeats 1400000
variable {K L : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  [Field L] [CharZero L] [Algebra L K] [DecidableEq L] [IsAlgClosed L]
  [Algebra.IsAlgebraic ℚ L] [IsScalarTower ℚ L K]

def Entry77Frames {σ X F K : Type} [Fintype σ] [Field F] [CharZero F] [NormedField K] [CharZero K] [CompleteSpace K]
    [IsUltrametricDist K] [Algebra F K] (N : ℝ)
    (E₀ : WeierstrassCurve F) (E : X → WeierstrassCurve F)
    (Bp : X → Matrix (Fin 2) (Fin 2) K) : Prop :=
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
      (∀ s, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ u)^n) (e s)) ∧ M u e = Bp t

theorem entry77_at_frames (prime : ℕ) [Fact prime.Prime] (t₀ : L)
    [NormedAlgebra ℚ_[prime] K]
    [(legendreShiftModel t₀).IsElliptic]
    (hj : IsIntegral ℤ (legendreShiftModel t₀).j) (potential : entry77Potential L K) :
    ∃ (H : WeierstrassCurve (traceTransportBall K)) (_ : H.IsElliptic) (v : VariableChange L),
    H.map (traceTransportBall K).subtype = v.map (algebraMap L K) • legendreShiftModel (algebraMap L K t₀) ∧
    ∀ᶠ z in 𝓝 (algebraMap L K t₀),
    ∃ H' : WeierstrassCurve (traceTransportBall K),
    H'.map (traceTransportBall K).subtype = v.map (algebraMap L K) • legendreShiftModel z ∧
    H'.map (residue _) = H.map (residue _) ∧ H'.IsElliptic ∧
    ∃ B : Matrix (Fin 2) (Fin 2) K, (B.det = 1 ∧ TransportLineIntrinsic H H' B⁻¹) ∧
    (∀ C : Matrix (Fin 2) (Fin 2) K, C.det = 1 ∧ TransportLineIntrinsic H H' C⁻¹ → C = B) ∧
    ∀ t : L, algebraMap L K t = z →
    (∀ (σ : Type) [Fintype σ] (N : ℝ), Entry77Frames (σ:=σ) N
      (v • legendreShiftModel t₀) (fun _ : Unit => v • legendreShiftModel t) (fun _ => B)) ∧
    ∀ e : L,
    Entry76Chosen L prime B →
    let D := entry77JetD (z - algebraMap L K t₀) (algebraMap L K t₀)
    let x := entry77X (z - algebraMap L K t₀) (algebraMap L K t₀)
    ∀ f g : entry77Ring (z - algebraMap L K t₀), D (D f) = -(x*(x-1))*f → D (D g) = -(x*(x-1))*g →
    entry77Center (z - algebraMap L K t₀) f = 1 → entry77Center (z - algebraMap L K t₀) g = 0 →
    entry77Center (z - algebraMap L K t₀) (D f) = algebraMap L K e → entry77Center (z - algebraMap L K t₀) (D g) = 1 →
    entry77Endpoint (z - algebraMap L K t₀) f * entry77Endpoint (z - algebraMap L K t₀) (D g) - entry77Endpoint (z - algebraMap L K t₀) g * entry77Endpoint (z - algebraMap L K t₀) (D f) = 1 ∧
    ∀ p : MvPolynomial (Fin 2 × Fin 2) L,
      aeval (fun ij => (!![entry77Endpoint (z - algebraMap L K t₀) f,entry77Endpoint (z - algebraMap L K t₀) g;
        entry77Endpoint (z - algebraMap L K t₀) (D f),entry77Endpoint (z - algebraMap L K t₀) (D g)] :
        Matrix (Fin 2) (Fin 2) K) ij.1 ij.2) p = 0 ↔
        X (0,0) * X (1,1) - X (0,1) * X (1,0) - 1 ∣ p := by
  obtain ⟨H,good,v,h,near⟩ := entry77_at_ball (K:=K) prime t₀ hj potential
  refine ⟨H,good,v,h,?_⟩
  filter_upwards [near] with z hz
  obtain ⟨H',hm,hr,hell,B,hB,uniq,main⟩ := hz
  refine ⟨H',hm,hr,hell,B,hB,uniq,?_⟩
  intro t ht
  constructor
  · intro σ inst N
    rw [← ht] at hm
    exact entry77SharedActual (σ:=σ) prime N (v • legendreShiftModel t₀)
      (fun _ : Unit => v • legendreShiftModel t) H (fun _ => H')
      (entry77SharedLegendre t₀ H v h) (fun _ => entry77SharedLegendre t H' v hm)
      (fun _ => hr) (fun _ => B) (fun _ => uniq)
  · intro e chosen
    exact main t e ht (Entry76Chosen.pure (L:=L) (prime:=prime) chosen)
#print axioms entry77_at_frames
end Q484.Katz

