import Q484.Crystal.ExceptionNeroFirstManyAlgebraic
import Q484.Crystal.ExceptionNeroFirstQuotientNatural
namespace Q484.Crystal.NeroFirstCopy
open Module Q484.CrystalFull Q484.JointCrystal

theorem cupQDet23 {k K F V W : Type} [Field k] [Field K] [CharZero K] [Field F]
    [Algebra k K] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (i : Fin 4) (τ : F →+* k) (A : Matrix (Fin 2) (Fin 2) F)
    (f : Basis (Fin 2) k V) (d : Basis (Fin 2) k W) (q : V →ₗ[k] W)
    (matrix : (LinearMap.toMatrix f d q).transpose = ((firstQuotientScale i : F) • A).map τ)
    (hA : A.det = 1) :
    (LinearMap.toMatrix (f.baseChange K) (d.baseChange K) (q.baseChange K)).det =
      (firstQuotientScale i : K)^2 ∧ (firstQuotientScale i : K)^2 ≠ 0 := by
  constructor
  · have hk (M : Matrix (Fin 2) (Fin 2) k) :
        (M.map (algebraMap k K)).det = algebraMap k K M.det := by
      simp [Matrix.det_fin_two]
    have hF (M : Matrix (Fin 2) (Fin 2) F) :
        (M.map τ).det = τ M.det := by
      simp [Matrix.det_fin_two]
    rw [← Matrix.det_transpose, firstMatrixExtend, matrix, hk, hF, Matrix.det_smul,
      Fintype.card_fin, hA, mul_one]
    simp only [map_pow, map_natCast]
  · apply pow_ne_zero
    fin_cases i <;> norm_num [firstQuotientScale]

#print axioms cupQDet23
end Q484.Crystal.NeroFirstCopy

