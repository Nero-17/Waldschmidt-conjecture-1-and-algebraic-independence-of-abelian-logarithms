import Q484.Katz.Entry77Short
import Q484.Katz.Entry77Jet
import Q484.Katz.Entry77Sign

namespace Q484.Katz
open Q484.Crystal MvPolynomial
set_option maxHeartbeats 1400000
variable {K L : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  [Field L] [CharZero L] [Algebra L K] [DecidableEq L] [IsAlgClosed L]
  [Algebra.IsAlgebraic ℚ L] [IsScalarTower ℚ L K]
  {prime : ℕ} [Fact prime.Prime] {B : Matrix (Fin 2) (Fin 2) K}

theorem Entry77Pure.jetSolution (h : Entry77Pure L prime B) (t₀ t e : L)
    (u : K) (eq : algebraMap L K t₀ + u = algebraMap L K t) :
    let D := entry77JetD u (algebraMap L K t₀)
    let x := entry77X u (algebraMap L K t₀)
    ∀ (Y : Matrix (Fin 2) (Fin 2) (entry77Ring u)),
    Y.map D = entry77GaugeA x * Y →
    Y.map (entry77Center u) = 1 →
    Y.map (entry77Endpoint u) * (entry77Sign K * B * entry77Sign K) = 1 →
    ∀ f g : entry77Ring u, D (D f) = -(x*(x-1))*f → D (D g) = -(x*(x-1))*g →
    entry77Center u f = 1 → entry77Center u g = 0 →
    entry77Center u (D f) = algebraMap L K e → entry77Center u (D g) = 1 →
    entry77Endpoint u f * entry77Endpoint u (D g) - entry77Endpoint u g * entry77Endpoint u (D f) = 1 ∧
    ∀ p : MvPolynomial (Fin 2 × Fin 2) L,
      aeval (fun ij => (!![entry77Endpoint u f,entry77Endpoint u g;
        entry77Endpoint u (D f),entry77Endpoint u (D g)] :
        Matrix (Fin 2) (Fin 2) K) ij.1 ij.2) p = 0 ↔
        X (0,0) * X (1,1) - X (0,1) * X (1,0) - 1 ∣ p := by
  intro D x Y system init transport f g hf hg f0 g0 df0 dg0
  obtain ⟨hb,ideal⟩ := Entry77Pure.ideal L prime h
  obtain ⟨hd,rel⟩ := entry77_sign (L:=L) B hb ideal
  refine entry77_ideal_short hd rel t₀ t e (entry77JetD u (algebraMap L K t₀))
    (entry77Jet_prod u _) (entry77Center u) (entry77Endpoint u)
    (entry77Jet_constant u _) (entry77Jet_dc u _) (entry77X u (algebraMap L K t₀))
    (entry77Jet_dx u _) (entry77X_center u _) ?_ Y system init transport f g hf hg f0 g0 df0 dg0
  rw [entry77X_endpoint,eq]

#print axioms Entry77Pure.jetSolution
end Q484.Katz
