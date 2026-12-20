import Q484.Crystal.KatzOrbit
namespace Q484.JointCrystal
open Q484.Crystal MvPolynomial
variable {F K : Type*} [Field F] [Field K] [Algebra F K]

theorem entry75KatzTranspose {M : Matrix (Fin 2) (Fin 2) K}
    (h : KatzOrbit F M) : KatzOrbit F M.transpose := by
  intro p hp T ht hd
  have swap (A : Matrix (Fin 2) (Fin 2) K) :
      aeval (fun ij : Fin 2 × Fin 2 => A ij.1 ij.2) (rename Prod.swap p) =
      aeval (fun ij : Fin 2 × Fin 2 => A.transpose ij.1 ij.2) p := by
    have e : (aeval (fun ij : Fin 2 × Fin 2 => A ij.1 ij.2) :
        MvPolynomial (Fin 2 × Fin 2) F →ₐ[F] K).comp (rename Prod.swap) =
        aeval (fun ij : Fin 2 × Fin 2 => A.transpose ij.1 ij.2) := by
      ext ij
      simp
    exact DFunLike.congr_fun e p
  have e := h (rename Prod.swap p) ((swap M).trans hp) T.transpose
    (by simpa using ht) (by simpa using hd)
  exact ((swap T.transpose).trans (by rw [Matrix.transpose_transpose])).symm.trans e

#print axioms entry75KatzTranspose
end Q484.JointCrystal
