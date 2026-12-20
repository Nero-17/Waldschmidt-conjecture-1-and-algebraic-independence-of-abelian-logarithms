import Q484.CrystalFull.LegendreShiftIdeal

namespace Q484.Katz
open Q484.Crystal MvPolynomial
variable {L : Type*} [Field L]

def entry77Diagonal (K : Type*) [Field K] [Algebra L K] (a : Lˣ) :
    Matrix (Fin 2) (Fin 2) K :=
  !![algebraMap L K a.val,0;0,algebraMap L K (a⁻¹).val]

variable {K : Type*} [Field K] [Algebra L K]
local notation "Idx" => Fin 2 × Fin 2

theorem entry77Diagonal_det (a : Lˣ) : (entry77Diagonal K a).det = 1 := by
  rw [Matrix.det_fin_two]
  change algebraMap L K a.val * algebraMap L K (a⁻¹).val - 0 * 0 = 1
  rw [zero_mul,sub_zero]
  rw [← map_mul, Units.mul_inv, map_one]

theorem entry77Diagonal_inv (a : Lˣ) : (entry77Diagonal K a)⁻¹ = entry77Diagonal K a⁻¹ := by
  rw [Matrix.inv_def,entry77Diagonal_det]
  simp [entry77Diagonal,Matrix.adjugate_fin_two]

theorem entry77_diagonal (a : Lˣ) (B : Matrix (Fin 2) (Fin 2) K) (hb : B.det = 1)
    (ideal : ∀ p : MvPolynomial Idx L,
      aeval (fun ij => B ij.1 ij.2) p = 0 ↔ legendreSLRelation L ∣ p) :
    (entry77Diagonal K a * B * (entry77Diagonal K a)⁻¹).det = 1 ∧
    ∀ p : MvPolynomial Idx L,
      aeval (fun ij => (entry77Diagonal K a * B * (entry77Diagonal K a)⁻¹) ij.1 ij.2) p = 0 ↔
        legendreSLRelation L ∣ p := by
  rw [entry77Diagonal_inv]
  constructor
  · rw [Matrix.det_mul, Matrix.det_mul, hb, entry77Diagonal_det, entry77Diagonal_det, one_mul, one_mul]
  let s (b : Lˣ) : MvPolynomial Idx L →ₐ[L] MvPolynomial Idx L :=
    aeval (fun ij => if ij.1 = ij.2 then X ij else
      if ij.1 = 0 then C (b.val ^ 2) * X ij else C ((b⁻¹).val ^ 2) * X ij)
  have prod (b : Lˣ) : (C (b.val ^ 2) : MvPolynomial Idx L) * C ((b⁻¹).val ^ 2) = 1 := by
    rw [← map_mul, ← mul_pow, Units.mul_inv, one_pow, map_one]
  have rel (b : Lˣ) : s b (legendreSLRelation L) = legendreSLRelation L := by
    simp only [s,legendreSLRelation,map_sub,map_mul,map_one,aeval_X,zero_ne_one,one_ne_zero,if_false,if_true]
    rw [mul_mul_mul_comm,prod,one_mul] <;> simp_all only [MvPolynomial.algebraMap_eq,if_false,aeval_X,map_mul,aeval_C,← mul_assoc,mul_comm (C ((a⁻¹).val ^ 2)) (C (a.val ^ 2)),prod,one_mul]
  have inv : (s a⁻¹).comp (s a) = AlgHom.id _ _ := by
    ext1 ⟨i,j⟩
    by_cases e : i = j <;> simp only [e,s,AlgHom.comp_apply,AlgHom.id_apply,aeval_X,if_false,if_true]
    by_cases f : i = 0 <;> simp only [f,s,AlgHom.comp_apply,AlgHom.id_apply,aeval_X,aeval_C,map_mul,zero_ne_one,one_ne_zero,if_false,if_true,inv_inv,← mul_assoc,mul_comm (C ((a⁻¹).val ^ 2)) (C (a.val ^ 2)),prod,one_mul] <;> simp_all only [MvPolynomial.algebraMap_eq,if_false,aeval_X,map_mul,aeval_C,← mul_assoc,mul_comm (C ((a⁻¹).val ^ 2)) (C (a.val ^ 2)),prod,one_mul]
  have ev : (aeval (fun ij : Idx => B ij.1 ij.2)).comp (s a) =
      aeval (fun ij => (entry77Diagonal K a * B * entry77Diagonal K a⁻¹) ij.1 ij.2) := by
    have u : algebraMap L K a.val * algebraMap L K (a⁻¹).val = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    simp only [Units.val_inv_eq_inv_val, map_inv₀] at u
    ext1 ⟨i,j⟩
    fin_cases i <;> fin_cases j <;>
      simp [s,entry77Diagonal,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] <;>
      first | ring1 | linear_combination -B 0 0 * u | linear_combination -B 1 1 * u
  intro p
  rw [← ev,AlgHom.comp_apply,ideal]
  constructor
  · intro h
    have eq : s a⁻¹ (s a p) = p := DFunLike.congr_fun inv p
    simpa only [rel,eq] using map_dvd (s a⁻¹) h
  · intro h
    simpa only [rel] using map_dvd (s a) h

#print axioms entry77_diagonal
end Q484.Katz
