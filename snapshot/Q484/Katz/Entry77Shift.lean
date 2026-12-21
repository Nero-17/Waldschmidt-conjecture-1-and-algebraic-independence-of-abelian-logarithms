import Q484.Katz.Entry77Pure
import Q484.CrystalFull.LegendreShiftIdealMatrix
import Q484.CrystalFull.LegendreShiftActual

namespace Q484.Katz
open Q484.Crystal MvPolynomial
set_option maxHeartbeats 1600000
variable {L K : Type} [Field L] [CharZero L] [Field K] [CharZero K] [Algebra L K]

theorem entry77_shift_iff (t₀ t e : L) (B H : Matrix (Fin 2) (Fin 2) K)
    (hb : B.det = 1)
    (transport : H * legendreShiftR (algebraMap L K t₀) * B = legendreShiftR (algebraMap L K t)) :
    (∀ p : MvPolynomial (Fin 2 × Fin 2) L,
      aeval (fun ij => (H * legendreShiftC (algebraMap L K e)) ij.1 ij.2) p = 0 ↔
        legendreSLRelation L ∣ p) ↔
    (∀ p : MvPolynomial (Fin 2 × Fin 2) L,
      aeval (fun ij => B ij.1 ij.2) p = 0 ↔ legendreSLRelation L ∣ p) := by
  have move : H * legendreShiftC (algebraMap L K e) =
      legendreShiftF (algebraMap L K t₀) (algebraMap L K t) B * legendreShiftC (algebraMap L K e) :=
    legendre_change_basis _ _ _ _ _ _ _ (legendreShiftR_mul_inv _)
      (Matrix.mul_nonsing_inv B (by rw [hb]; exact isUnit_one)) transport
  rw [move]
  exact legendreShiftIdealMatrix t₀ t e B hb

variable [DecidableEq L] [IsAlgClosed L] [Algebra.IsAlgebraic ℚ L] [IsScalarTower ℚ L K]
    {prime : ℕ} [Fact prime.Prime] {B : Matrix (Fin 2) (Fin 2) K}

theorem Entry77Pure.shift (h : Entry77Pure L prime B) (t₀ t e : L)
    (F : Matrix (Fin 2) (Fin 2) K)
    (hF : F = legendreShiftF (algebraMap L K t₀) (algebraMap L K t) B *
      legendreShiftC (algebraMap L K e)) :
    F.det = 1 ∧ ∀ p : MvPolynomial (Fin 2 × Fin 2) L,
      aeval (fun ij => F ij.1 ij.2) p = 0 ↔ legendreSLRelation L ∣ p := by
  obtain ⟨hb,ideal⟩ := Entry77Pure.ideal L prime h
  rw [hF]
  exact ⟨legendreShiftFC_det _ _ _ _ hb,(legendreShiftIdealMatrix t₀ t e B hb).mpr ideal⟩

theorem Entry77Pure.wronskian (h : Entry77Pure L prime B) (t₀ t e : L)
    (H : Matrix (Fin 2) (Fin 2) K)
    (transport : H * legendreShiftR (algebraMap L K t₀) * B = legendreShiftR (algebraMap L K t))
    (f g Df Dg : K) (values : !![f,g;Df,Dg] = H * legendreShiftC (algebraMap L K e)) :
    f * Dg - g * Df = 1 ∧ ∀ p : MvPolynomial (Fin 2 × Fin 2) L,
      aeval (fun ij => (!![f,g;Df,Dg] : Matrix (Fin 2) (Fin 2) K) ij.1 ij.2) p = 0 ↔
        X (0,0) * X (1,1) - X (0,1) * X (1,0) - 1 ∣ p := by
  obtain ⟨hb,ideal⟩ := Entry77Pure.ideal L prime h
  have hd := legendreShift_transport_det _ _ H B transport hb
  have det : (!![f,g;Df,Dg] : Matrix (Fin 2) (Fin 2) K).det = 1 := by
    rw [values,Matrix.det_mul,hd,legendreShiftC_det,mul_one]
  rw [Matrix.det_fin_two] at det
  refine ⟨det,?_⟩
  rw [values]
  exact (entry77_shift_iff t₀ t e B H hb transport).mpr ideal

#print axioms entry77_shift_iff
#print axioms Entry77Pure.shift
#print axioms Entry77Pure.wronskian
end Q484.Katz
