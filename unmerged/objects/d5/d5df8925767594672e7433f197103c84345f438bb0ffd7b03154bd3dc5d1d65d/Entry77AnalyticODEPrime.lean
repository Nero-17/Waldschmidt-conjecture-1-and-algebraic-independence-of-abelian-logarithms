import Q484.Katz.Entry77AtPrime
import Q484.Katz.Entry77AnalyticODE

namespace Q484.Katz
open Filter Topology IsLocalRing WeierstrassCurve Q484.Crystal Q484.CrystalFull MvPolynomial
set_option maxHeartbeats 1400000
variable {K L : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  [Field L] [CharZero L] [Algebra L K] [DecidableEq L] [IsAlgClosed L]
  [Algebra.IsAlgebraic ℚ L] [IsScalarTower ℚ L K]

theorem entry77_at_prime_unscaled (prime : ℕ) [Fact prime.Prime] (t₀ : L)
    [NormedAlgebra ℚ_[prime] K]
    (H : WeierstrassCurve (traceTransportBall K)) [H.IsElliptic]
    (v : VariableChange L)
    (h : H.map (traceTransportBall K).subtype = v.map (algebraMap L K) • legendreShiftModel (algebraMap L K t₀)) :
    ∃ n : ℕ, ∀ᶠ z in 𝓝 (algebraMap L K t₀),
    ∃ u : traceTransportBall K, ‖(u:K)‖ < 1 ∧ algebraMap L K t₀ + (prime:K)^n*(u:K) = z ∧
    ∃ H' : WeierstrassCurve (traceTransportBall K),
    H'.map (traceTransportBall K).subtype = v.map (algebraMap L K) • legendreShiftModel z ∧
    H'.map (residue _) = H.map (residue _) ∧ H'.IsElliptic ∧
    ∀ t e : L, algebraMap L K t = z →
    ∀ B : Matrix (Fin 2) (Fin 2) K, Entry77Pure L prime B → TransportLineIntrinsic H H' B⁻¹ →
    let D := entry77JetD ((prime:K)^n*(u:K)) (algebraMap L K t₀)
    let x := entry77X ((prime:K)^n*(u:K)) (algebraMap L K t₀)
    ∀ f g : entry77Ring ((prime:K)^n*(u:K)), D (D f) = -(x*(x-1))*f → D (D g) = -(x*(x-1))*g →
    entry77Center ((prime:K)^n*(u:K)) f = 1 → entry77Center ((prime:K)^n*(u:K)) g = 0 →
    entry77Center ((prime:K)^n*(u:K)) (D f) = algebraMap L K e → entry77Center ((prime:K)^n*(u:K)) (D g) = 1 →
    entry77Endpoint ((prime:K)^n*(u:K)) f * entry77Endpoint ((prime:K)^n*(u:K)) (D g) - entry77Endpoint ((prime:K)^n*(u:K)) g * entry77Endpoint ((prime:K)^n*(u:K)) (D f) = 1 ∧
    ∀ p : MvPolynomial (Fin 2 × Fin 2) L,
      aeval (fun ij => (!![entry77Endpoint ((prime:K)^n*(u:K)) f,entry77Endpoint ((prime:K)^n*(u:K)) g;
        entry77Endpoint ((prime:K)^n*(u:K)) (D f),entry77Endpoint ((prime:K)^n*(u:K)) (D g)] :
        Matrix (Fin 2) (Fin 2) K) ij.1 ij.2) p = 0 ↔
        X (0,0) * X (1,1) - X (0,1) * X (1,0) - 1 ∣ p := by
  obtain ⟨n,hn⟩ := entry77_at_prime prime t₀ H v h
  refine ⟨n,?_⟩
  filter_upwards [hn] with z hz
  obtain ⟨u,hu,hz,H',hm,hr,hell,main⟩ := hz
  refine ⟨u,hu,hz,H',hm,hr,hell,?_⟩
  intro t e ht B bp bt D x f g hf hg f0 g0 df0 dg0
  have hnz : (prime:K)^n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : prime.Prime).ne_zero)
  have res := main t e ht B bp bt (entry77Rescale (u:K) _ f) (entry77Rescale (u:K) _ g)
    (entry77Rescale_ode (u:K) (algebraMap L K t₀) _ hnz f hf)
    (entry77Rescale_ode (u:K) (algebraMap L K t₀) _ hnz g hg)
    ((entry77Rescale_center _ _ f).trans f0) ((entry77Rescale_center _ _ g).trans g0)
    (by rw [entry77Rescale_D _ _ _ hnz,entry77Rescale_center]; exact df0)
    (by rw [entry77Rescale_D _ _ _ hnz,entry77Rescale_center]; exact dg0)
  simp only [entry77Rescale_D _ _ _ hnz,entry77Rescale_endpoint] at res
  exact res

#print axioms entry77_at_prime_unscaled
end Q484.Katz
