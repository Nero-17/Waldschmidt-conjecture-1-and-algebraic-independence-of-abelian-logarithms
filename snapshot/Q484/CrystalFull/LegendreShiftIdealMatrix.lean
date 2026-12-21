import Q484.CrystalFull.LegendreShiftIdeal
import Q484.CrystalFull.LegendreShiftDet
namespace Q484.Crystal
open MvPolynomial
set_option maxHeartbeats 3200000
local notation "Idx" => Fin 2 × Fin 2
variable {K A : Type*} [Field K] [CharZero K] [Field A] [CharZero A] [Algebra K A]

theorem legendreShiftAdj_formula (t₀ t e : A) (B : Matrix (Fin 2) (Fin 2) A) :
    (fun ij : Idx => (legendreShiftR t * B.adjugate * legendreShiftRInv t₀ *
      legendreShiftC e) ij.1 ij.2) =
    legendreShearAdj ((1-2*t)/3) (e-(1-2*t₀)/3) (fun ij => B ij.1 ij.2) := by
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [legendreShiftR,legendreShiftRInv,legendreShiftC,Matrix.adjugate_fin_two,
      Matrix.mul_apply,Fin.sum_univ_two,legendreShearAdj] <;> ring

theorem legendreShiftIdealMatrix (t₀ t e : K) (B : Matrix (Fin 2) (Fin 2) A) (hB : B.det = 1) :
    (∀ p : MvPolynomial Idx K,
      aeval (fun ij : Idx => (legendreShiftF (algebraMap K A t₀) (algebraMap K A t) B *
        legendreShiftC (algebraMap K A e)) ij.1 ij.2) p = 0 ↔ legendreSLRelation K ∣ p) ↔
    (∀ p : MvPolynomial Idx K,
      aeval (fun ij : Idx => B ij.1 ij.2) p = 0 ↔ legendreSLRelation K ∣ p) := by
  have inv : B⁻¹ = B.adjugate := by simp [Matrix.inv_def,hB]
  unfold legendreShiftF
  rw [inv,legendreShiftAdj_formula]
  simpa only [map_div₀,map_sub,map_one,map_mul,map_ofNat] using
    (legendreShiftIdeal ((1-2*t)/3) (e-(1-2*t₀)/3) (fun ij : Idx => B ij.1 ij.2))
#print axioms legendreShiftIdealMatrix
end Q484.Crystal
