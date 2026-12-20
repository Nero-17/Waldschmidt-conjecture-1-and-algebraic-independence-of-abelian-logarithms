import Q484.Katz.Entry77AnalyticODEPrime
import Q484.Katz.Entry77CanonicalAt
namespace Q484.Katz
open Filter Topology IsLocalRing WeierstrassCurve Q484.Crystal Q484.CrystalFull MvPolynomial
set_option maxHeartbeats 1400000
variable {K L : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  [Field L] [CharZero L] [Algebra L K] [DecidableEq L] [IsAlgClosed L]
  [Algebra.IsAlgebraic ℚ L] [IsScalarTower ℚ L K]

theorem entry77_at_prime_canonical (prime : ℕ) [Fact prime.Prime] (t₀ : L)
    [NormedAlgebra ℚ_[prime] K]
    (H : WeierstrassCurve (traceTransportBall K)) [H.IsElliptic]
    [Algebra (ZMod prime) (ResidueField (traceTransportBall K))]
    [IsAdicComplete (Ideal.span {(prime:traceTransportBall K)}) (traceTransportBall K)]
    (alg : ∀ i, IsAlgebraic (ZMod prime) (residue (traceTransportBall K) (jetModelCoeffs H i)))
    (v : VariableChange L)
    (h : H.map (traceTransportBall K).subtype = v.map (algebraMap L K) • legendreShiftModel (algebraMap L K t₀)) :
    ∃ n : ℕ, ∀ᶠ z in 𝓝 (algebraMap L K t₀),
    ∃ u : traceTransportBall K, ‖(u:K)‖ < 1 ∧ algebraMap L K t₀ + (prime:K)^n*(u:K) = z ∧
    ∃ H' : WeierstrassCurve (traceTransportBall K),
    H'.map (traceTransportBall K).subtype = v.map (algebraMap L K) • legendreShiftModel z ∧
    H'.map (residue _) = H.map (residue _) ∧ H'.IsElliptic ∧
    ∃ B : Matrix (Fin 2) (Fin 2) K, (B.det = 1 ∧ TransportLineIntrinsic H H' B⁻¹) ∧
    (∀ C : Matrix (Fin 2) (Fin 2) K, C.det = 1 ∧ TransportLineIntrinsic H H' C⁻¹ → C = B) ∧
    ∀ t e : L, algebraMap L K t = z →
    Entry77Pure L prime B →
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
  obtain ⟨n,hn⟩ := entry77_at_prime_unscaled prime t₀ H v h
  have hp : ‖(prime:K)‖ = 1/(prime:ℝ) := by
    rw [← map_natCast (algebraMap ℚ_[prime] K),norm_algebraMap,norm_one,mul_one]
    simpa [one_div] using (Padic.norm_p (p:=prime))
  refine ⟨n,?_⟩
  filter_upwards [hn] with z hz
  obtain ⟨u,hu,hz,H',hm,hr,hell,main⟩ := hz
  obtain ⟨B,hB,uniq⟩ := entry77Canonical (p:=prime) hp H H' hr.symm alg
  exact ⟨u,hu,hz,H',hm,hr,hell,B,hB,uniq,fun t e ht bp => main t e ht B bp hB.2⟩
#print axioms entry77_at_prime_canonical
end Q484.Katz

