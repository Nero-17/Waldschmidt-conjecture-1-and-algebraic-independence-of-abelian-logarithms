import Q484.CrystalFull.LegendreShiftIdeal

namespace Q484.Katz
open Q484.Crystal MvPolynomial

def entry77Sign (K : Type*) [CommRing K] : Matrix (Fin 2) (Fin 2) K :=
  !![1,0;0,-1]

theorem entry77_sign {L K : Type*} [CommRing L] [CommRing K] [Algebra L K]
    (B : Matrix (Fin 2) (Fin 2) K) (hb : B.det = 1)
    (ideal : ∀ p : MvPolynomial (Fin 2 × Fin 2) L,
      aeval (fun ij => B ij.1 ij.2) p = 0 ↔ legendreSLRelation L ∣ p) :
    (entry77Sign K * B * entry77Sign K).det = 1 ∧
    ∀ p : MvPolynomial (Fin 2 × Fin 2) L,
      aeval (fun ij => (entry77Sign K * B * entry77Sign K) ij.1 ij.2) p = 0 ↔
        legendreSLRelation L ∣ p := by
  constructor
  · rw [Matrix.det_mul, Matrix.det_mul, hb]
    simp [entry77Sign, Matrix.det_fin_two]
  let s : MvPolynomial (Fin 2 × Fin 2) L →ₐ[L] MvPolynomial (Fin 2 × Fin 2) L :=
    aeval (fun ij => if ij.1 = ij.2 then X ij else -X ij)
  have rel : s (legendreSLRelation L) = legendreSLRelation L := by
    simp [s,legendreSLRelation]
  have inv : s.comp s = AlgHom.id _ _ := by
    ext ⟨i,j⟩
    by_cases e : i = j <;> simp [s,e]
  have ev : (aeval (fun ij : Fin 2 × Fin 2 => B ij.1 ij.2)).comp s =
      aeval (fun ij => (entry77Sign K * B * entry77Sign K) ij.1 ij.2) := by
    ext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;>
      simp [s,entry77Sign,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  intro p
  rw [← ev,AlgHom.comp_apply,ideal]
  constructor
  · intro h
    have eq : s (s p) = p := DFunLike.congr_fun inv p
    simpa only [rel,eq] using map_dvd s h
  · intro h
    simpa only [rel] using map_dvd s h

#print axioms entry77_sign
end Q484.Katz
