import Q484.Katz.Entry77JetScale
import Q484.Katz.Entry77Diagonal
import Q484.Katz.Entry77Sign
import Q484.Katz.Entry77Short

namespace Q484.Katz
open Q484.Crystal MvPolynomial
set_option maxHeartbeats 1400000
variable {K L : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  [Field L] [CharZero L] [Algebra L K] [DecidableEq L] [IsAlgClosed L]
  [Algebra.IsAlgebraic ℚ L] [IsScalarTower ℚ L K]
  {prime : ℕ} [Fact prime.Prime] {B : Matrix (Fin 2) (Fin 2) K}

theorem Entry77Pure.scaledSolution (h : Entry77Pure L prime B) (t₀ t e : L)
    (a : Lˣ) (u δ : K) (hδ : δ ≠ 0) (eq : algebraMap L K t₀ + δ*u = algebraMap L K t) :
    let ρ := algebraMap L K a.val
    let D := entry77ScaledD u (algebraMap L K t₀) δ
    let x := entry77ScaledX u (algebraMap L K t₀) δ
    ∀ (Y : Matrix (Fin 2) (Fin 2) (entry77Ring u)),
    Y.map D = entry77GaugeA x * Y →
    Y.map (entry77Center u) = 1 →
    Y.map (entry77Endpoint u) = !![ρ,0;0,-ρ⁻¹] * B⁻¹ * !![ρ⁻¹,0;0,-ρ] →
    ∀ f g : entry77Ring u, D (D f) = -(x*(x-1))*f → D (D g) = -(x*(x-1))*g →
    entry77Center u f = 1 → entry77Center u g = 0 →
    entry77Center u (D f) = algebraMap L K e → entry77Center u (D g) = 1 →
    entry77Endpoint u f * entry77Endpoint u (D g) - entry77Endpoint u g * entry77Endpoint u (D f) = 1 ∧
    ∀ p : MvPolynomial (Fin 2 × Fin 2) L,
      aeval (fun ij => (!![entry77Endpoint u f,entry77Endpoint u g;
        entry77Endpoint u (D f),entry77Endpoint u (D g)] :
        Matrix (Fin 2) (Fin 2) K) ij.1 ij.2) p = 0 ↔
        X (0,0) * X (1,1) - X (0,1) * X (1,0) - 1 ∣ p := by
  intro ρ D x Y system init transport f g hf hg f0 g0 df0 dg0
  obtain ⟨hb,ideal⟩ := Entry77Pure.ideal L prime h
  obtain ⟨hd,rel⟩ := entry77_sign (L:=L) B hb ideal
  obtain ⟨hD,hrel⟩ := entry77_diagonal a _ hd rel
  refine entry77_ideal_short hD hrel t₀ t e D (entry77Scaled_prod u _ δ)
    (entry77Center u) (entry77Endpoint u) (entry77Scaled_constant u _ δ hδ)
    (entry77Scaled_dc u _ δ) x (entry77Scaled_dx u _ δ hδ)
    (entry77ScaledX_center u _ δ) ?_ Y system init ?_ f g hf hg f0 g0 df0 dg0
  · exact (entry77ScaledX_endpoint u (algebraMap L K t₀) δ).trans eq
  have hr : ρ ≠ 0 := (map_ne_zero _).mpr a.ne_zero
  have hv : algebraMap L K (a⁻¹).val = ρ⁻¹ := by rw [Units.val_inv_eq_inv_val,map_inv₀]
  have eq₁ : entry77Diagonal K a * entry77Sign K = !![ρ,0;0,-ρ⁻¹] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [entry77Diagonal,entry77Sign,hv,Matrix.mul_apply,Fin.sum_univ_two,ρ]
  have eq₂ : entry77Sign K * (entry77Diagonal K a)⁻¹ = !![ρ⁻¹,0;0,-ρ] := by
    rw [entry77Diagonal_inv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [entry77Sign,entry77Diagonal,Matrix.mul_apply,Fin.sum_univ_two,ρ]
  have prod : !![ρ⁻¹,0;0,-ρ] * !![ρ,0;0,-ρ⁻¹] = (1 : Matrix (Fin 2) (Fin 2) K) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,hr]
  have hu : IsUnit B.det := by rw [hb]; exact isUnit_one
  rw [transport,← Matrix.mul_assoc (entry77Diagonal K a) (entry77Sign K * B),
    ← Matrix.mul_assoc (entry77Diagonal K a),eq₁,Matrix.mul_assoc _ (entry77Sign K),eq₂]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc !![ρ⁻¹,0;0,-ρ] !![ρ,0;0,-ρ⁻¹],prod,one_mul,
    ← Matrix.mul_assoc B⁻¹,Matrix.nonsing_inv_mul B hu,one_mul,mul_eq_one_comm.mpr prod]

#print axioms Entry77Pure.scaledSolution
end Q484.Katz
