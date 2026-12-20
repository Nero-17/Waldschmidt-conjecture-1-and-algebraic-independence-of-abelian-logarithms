import Q484.Katz.Entry77AtCenter
namespace Q484.Katz
open Filter Topology IsLocalRing WeierstrassCurve Q484.Crystal Q484.CrystalFull MvPolynomial
set_option maxHeartbeats 1400000
variable {K L : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  [Field L] [CharZero L] [Algebra L K] [DecidableEq L] [IsAlgClosed L]
  [Algebra.IsAlgebraic ℚ L] [IsScalarTower ℚ L K]

theorem entry77_at_difference (prime : ℕ) [Fact prime.Prime] (t₀ : L)
    [NormedAlgebra ℚ_[prime] K]
    [(legendreShiftModel t₀).IsElliptic]
    [Algebra (ZMod prime) (ResidueField (traceTransportBall K))]
    [IsAdicComplete (Ideal.span {(prime:traceTransportBall K)}) (traceTransportBall K)]
    (hj : IsIntegral ℤ (legendreShiftModel t₀).j) (potential : entry77Potential L K) :
    ∃ (H : WeierstrassCurve (traceTransportBall K)) (_ : H.IsElliptic) (v : VariableChange L),
    H.map (traceTransportBall K).subtype = v.map (algebraMap L K) • legendreShiftModel (algebraMap L K t₀) ∧
    ∀ᶠ z in 𝓝 (algebraMap L K t₀),
    ∃ H' : WeierstrassCurve (traceTransportBall K),
    H'.map (traceTransportBall K).subtype = v.map (algebraMap L K) • legendreShiftModel z ∧
    H'.map (residue _) = H.map (residue _) ∧ H'.IsElliptic ∧
    ∃ B : Matrix (Fin 2) (Fin 2) K, (B.det = 1 ∧ TransportLineIntrinsic H H' B⁻¹) ∧
    (∀ C : Matrix (Fin 2) (Fin 2) K, C.det = 1 ∧ TransportLineIntrinsic H H' C⁻¹ → C = B) ∧
    ∀ t e : L, algebraMap L K t = z →
    Entry77Pure L prime B →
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
  obtain ⟨H,good,v,h,n,hn⟩ := entry77_at_center (K:=K) prime t₀ hj potential
  refine ⟨H,good,v,h,?_⟩
  filter_upwards [hn] with z hz
  obtain ⟨u,_,hu,main⟩ := hz
  have diff : z - algebraMap L K t₀ = (prime:K)^n*(u:K) := by
    rw [← hu,add_sub_cancel_left]
  rw [diff]
  exact main

#print axioms entry77_at_difference
end Q484.Katz
