import Q484.Katz.Entry77LongSolution
import Q484.Katz.Entry77LongPath

namespace Q484.Katz
open Filter Topology IsLocalRing WeierstrassCurve Q484.Crystal Q484.CrystalFull MvPolynomial
set_option maxHeartbeats 1400000
variable {K L : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  [Field L] [CharZero L] [Algebra L K] [DecidableEq L] [IsAlgClosed L]
  [Algebra.IsAlgebraic ℚ L] [IsScalarTower ℚ L K]

theorem entry77_nearby (prime : ℕ) [Fact prime.Prime] (t₀ : L)
    (p : K) (hp : p ≠ 0) (hp1 : ‖p‖ < 1)
    (H : WeierstrassCurve (traceTransportBall K)) [H.IsElliptic]
    (v : VariableChange K) (a : Lˣ) (ha : algebraMap L K a.val = v.u.val⁻¹)
    (h : H.map (traceTransportBall K).subtype = v • legendreShiftModel (algebraMap L K t₀)) :
    ∃ n : ℕ, ∀ᶠ z in 𝓝 (algebraMap L K t₀),
    ∃ u : traceTransportBall K, ‖(u:K)‖ < 1 ∧ algebraMap L K t₀ + p^n*(u:K) = z ∧
    ∃ H' : WeierstrassCurve (traceTransportBall K),
    H'.map (traceTransportBall K).subtype = v • legendreShiftModel z ∧
    H'.map (residue _) = H.map (residue _) ∧ H'.IsElliptic ∧
    ∀ t e : L, algebraMap L K t = z →
    ∀ B : Matrix (Fin 2) (Fin 2) K, Entry77Pure L prime B → TransportLineIntrinsic H H' B⁻¹ →
    let D := entry77ScaledD (u:K) (algebraMap L K t₀) (p^n)
    let x := entry77ScaledX (u:K) (algebraMap L K t₀) (p^n)
    ∀ f g : entry77Ring (u:K), D (D f) = -(x*(x-1))*f → D (D g) = -(x*(x-1))*g →
    entry77Center (u:K) f = 1 → entry77Center (u:K) g = 0 →
    entry77Center (u:K) (D f) = algebraMap L K e → entry77Center (u:K) (D g) = 1 →
    entry77Endpoint (u:K) f * entry77Endpoint (u:K) (D g) - entry77Endpoint (u:K) g * entry77Endpoint (u:K) (D f) = 1 ∧
    ∀ p : MvPolynomial (Fin 2 × Fin 2) L,
      aeval (fun ij => (!![entry77Endpoint (u:K) f,entry77Endpoint (u:K) g;
        entry77Endpoint (u:K) (D f),entry77Endpoint (u:K) (D g)] :
        Matrix (Fin 2) (Fin 2) K) ij.1 ij.2) p = 0 ↔
        X (0,0) * X (1,1) - X (0,1) * X (1,0) - 1 ∣ p := by
  obtain ⟨n,d,he,near⟩ := entry77LongPath p _ hp hp1 H v h
  refine ⟨n,?_⟩
  filter_upwards [near] with z hz
  obtain ⟨u,hu,ht,H',hH',hd,hres⟩ := hz
  have good : H'.IsElliptic := by
    constructor
    apply isUnit_of_map_unit (residue (traceTransportBall K))
    rw [← WeierstrassCurve.map_Δ,hres,WeierstrassCurve.map_Δ]
    exact H.isUnit_Δ.map _
  refine ⟨u,hu,ht,H',hH',hres,good,?_⟩
  intro t e ht' B frame line
  exact frame.longSolution t₀ t e a v ha u (p^n) (pow_ne_zero n hp) (ht.trans ht'.symm)
    d hu hd he line

#print axioms entry77_nearby
end Q484.Katz
