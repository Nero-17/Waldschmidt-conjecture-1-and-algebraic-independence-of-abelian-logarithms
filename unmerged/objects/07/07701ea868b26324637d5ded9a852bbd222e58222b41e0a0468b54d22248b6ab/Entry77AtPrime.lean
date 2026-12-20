import Q484.Katz.Entry77Nearby

namespace Q484.Katz
open Filter Topology IsLocalRing WeierstrassCurve Q484.Crystal Q484.CrystalFull MvPolynomial
set_option maxHeartbeats 1400000
variable {K L : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  [Field L] [CharZero L] [Algebra L K] [DecidableEq L] [IsAlgClosed L]
  [Algebra.IsAlgebraic ℚ L] [IsScalarTower ℚ L K]

theorem entry77_at_prime (prime : ℕ) [Fact prime.Prime] (t₀ : L)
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
    let D := entry77ScaledD (u:K) (algebraMap L K t₀) ((prime:K)^n)
    let x := entry77ScaledX (u:K) (algebraMap L K t₀) ((prime:K)^n)
    ∀ f g : entry77Ring (u:K), D (D f) = -(x*(x-1))*f → D (D g) = -(x*(x-1))*g →
    entry77Center (u:K) f = 1 → entry77Center (u:K) g = 0 →
    entry77Center (u:K) (D f) = algebraMap L K e → entry77Center (u:K) (D g) = 1 →
    entry77Endpoint (u:K) f * entry77Endpoint (u:K) (D g) - entry77Endpoint (u:K) g * entry77Endpoint (u:K) (D f) = 1 ∧
    ∀ p : MvPolynomial (Fin 2 × Fin 2) L,
      aeval (fun ij => (!![entry77Endpoint (u:K) f,entry77Endpoint (u:K) g;
        entry77Endpoint (u:K) (D f),entry77Endpoint (u:K) (D g)] :
        Matrix (Fin 2) (Fin 2) K) ij.1 ij.2) p = 0 ↔
        X (0,0) * X (1,1) - X (0,1) * X (1,0) - 1 ∣ p := by
  have hp : (prime:K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : prime.Prime).ne_zero
  have hp1 : ‖(prime:K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[prime] K),norm_algebraMap,norm_one,mul_one]
    exact Padic.norm_p_lt_one
  exact entry77_nearby prime t₀ (prime:K) hp hp1 H (v.map (algebraMap L K)) v.u⁻¹
    (by rw [Units.val_inv_eq_inv_val,map_inv₀]; rfl) h

#print axioms entry77_at_prime
end Q484.Katz
