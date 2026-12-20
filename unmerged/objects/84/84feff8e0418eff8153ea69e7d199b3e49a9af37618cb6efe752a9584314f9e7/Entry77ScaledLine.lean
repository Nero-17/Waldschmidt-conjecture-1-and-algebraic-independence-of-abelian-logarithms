import Q484.Katz.Entry77ScaledSolution
import Q484.Katz.Entry77ScaledMatrix
import Q484.Katz.Entry77EndpointScale

namespace Q484.Katz
open Q484.Crystal Q484.CrystalFull MvPolynomial
set_option maxHeartbeats 1400000
variable {K L : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  [Field L] [CharZero L] [Algebra L K] [DecidableEq L] [IsAlgClosed L]
  [Algebra.IsAlgebraic ℚ L] [IsScalarTower ℚ L K]
  {prime : ℕ} [Fact prime.Prime] {B : Matrix (Fin 2) (Fin 2) K}

theorem Entry77Pure.scaledLine (h : Entry77Pure L prime B) (t₀ t e : L)
    (a : Lˣ) (u δ : K) (hδ : δ ≠ 0) (eq : algebraMap L K t₀ + δ*u = algebraMap L K t)
    (line : TransportLineEndpoint (entry77ScaledA (algebraMap L K t₀) δ (algebraMap L K a.val))
      (entry77ScaledB (algebraMap L K t₀) δ (algebraMap L K a.val)) u B⁻¹) :
    let D := entry77ScaledD u (algebraMap L K t₀) δ
    let x := entry77ScaledX u (algebraMap L K t₀) δ
    ∀ f g : entry77Ring u, D (D f) = -(x*(x-1))*f → D (D g) = -(x*(x-1))*g →
    entry77Center u f = 1 → entry77Center u g = 0 →
    entry77Center u (D f) = algebraMap L K e → entry77Center u (D g) = 1 →
    entry77Endpoint u f * entry77Endpoint u (D g) - entry77Endpoint u g * entry77Endpoint u (D f) = 1 ∧
    ∀ p : MvPolynomial (Fin 2 × Fin 2) L,
      aeval (fun ij => (!![entry77Endpoint u f,entry77Endpoint u g;
        entry77Endpoint u (D f),entry77Endpoint u (D g)] :
        Matrix (Fin 2) (Fin 2) K) ij.1 ij.2) p = 0 ↔
        X (0,0) * X (1,1) - X (0,1) * X (1,0) - 1 ∣ p := by
  have hρ : algebraMap L K a.val ≠ 0 := (map_ne_zero _).mpr a.ne_zero
  obtain ⟨Y,system,init,endpoint⟩ := entry77EndpointScale u (algebraMap L K t₀) _ δ hρ _ _ _ line
    (fun disc => entry77ScaledMatrix (σ:=Unit) _ _ _ hδ hρ disc)
  exact h.scaledSolution t₀ t e a u δ hδ eq Y system init endpoint

#print axioms Entry77Pure.scaledLine
end Q484.Katz
