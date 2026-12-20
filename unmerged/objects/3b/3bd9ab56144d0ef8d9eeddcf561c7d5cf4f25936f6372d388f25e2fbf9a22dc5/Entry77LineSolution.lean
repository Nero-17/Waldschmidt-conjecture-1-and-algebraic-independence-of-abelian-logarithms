import Q484.Katz.Entry77JetSolution
import Q484.Katz.Entry77Endpoint
import Q484.Katz.Entry77InvariantMatrix

namespace Q484.Katz
open Q484.Crystal Q484.CrystalFull MvPolynomial
set_option maxHeartbeats 1400000
variable {K L : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  [Field L] [CharZero L] [Algebra L K] [DecidableEq L] [IsAlgClosed L]
  [Algebra.IsAlgebraic ℚ L] [IsScalarTower ℚ L K]
  {prime : ℕ} [Fact prime.Prime] {B : Matrix (Fin 2) (Fin 2) K}

theorem Entry77Pure.lineSolution (h : Entry77Pure L prime B) (t₀ t e : L)
    (u : K) (eq : algebraMap L K t₀ + u = algebraMap L K t)
    (line : TransportLineEndpoint (entry77LegA (algebraMap L K t₀))
      (entry77LegB (algebraMap L K t₀)) u B⁻¹) :
    let D := entry77JetD u (algebraMap L K t₀)
    let x := entry77X u (algebraMap L K t₀)
    ∀ f g : entry77Ring u, D (D f) = -(x*(x-1))*f → D (D g) = -(x*(x-1))*g →
    entry77Center u f = 1 → entry77Center u g = 0 →
    entry77Center u (D f) = algebraMap L K e → entry77Center u (D g) = 1 →
    entry77Endpoint u f * entry77Endpoint u (D g) - entry77Endpoint u g * entry77Endpoint u (D f) = 1 ∧
    ∀ p : MvPolynomial (Fin 2 × Fin 2) L,
      aeval (fun ij => (!![entry77Endpoint u f,entry77Endpoint u g;
        entry77Endpoint u (D f),entry77Endpoint u (D g)] :
        Matrix (Fin 2) (Fin 2) K) ij.1 ij.2) p = 0 ↔
        X (0,0) * X (1,1) - X (0,1) * X (1,0) - 1 ∣ p := by
  obtain ⟨Y,system,init,endpoint⟩ := entry77EndpointShort u (algebraMap L K t₀) _ _ _ line
    (fun disc => entry77Invariants (σ:=Unit) (RingHom.id K) _ disc)
  apply h.jetSolution t₀ t e u eq Y system init
  have jj : entry77Sign K * entry77Sign K = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [entry77Sign,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  have hu : IsUnit B.det := by rw [(Entry77Pure.ideal _ _ h).1]; exact isUnit_one
  rw [endpoint]
  change entry77Sign K * B⁻¹ * entry77Sign K * _ = 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (entry77Sign K) (entry77Sign K),jj,one_mul,
    ← Matrix.mul_assoc B⁻¹,Matrix.nonsing_inv_mul B hu,one_mul,jj]

#print axioms Entry77Pure.lineSolution
end Q484.Katz
