import Q484.Crystal.ExceptionFourMultiplicityLift

namespace Q484.NeroC

variable {K I J M N : Type} [Field K] [Fintype I] [Fintype J] [Fintype M] [Fintype N]
    [DecidableEq I] [DecidableEq J] [DecidableEq M] [DecidableEq N]

theorem factor (P : Matrix I M K) (Q : Matrix J N K) (A : Matrix I J K)
    (hc : ∀ j, ∃ x, P.mulVec x = fun i => A i j)
    (hr : ∀ i, ∃ y, Q.mulVec y = fun j => A i j) :
    ∃ H : Matrix M N K, A = P * H * Q.transpose := by
  classical
  choose y hy using hr
  let S := LinearMap.range P.mulVecLin
  let r := S.subtype.comp S.subtype.leftInverse
  have fixed (j : J) : r (fun i => A i j) = fun i => A i j := by
    let a : S := ⟨fun i => A i j, hc j⟩
    exact congrArg S.subtype (LinearMap.leftInverse_apply_of_inj S.ker_subtype a)
  have pre (n : N) : ∃ x, P.mulVec x = r (fun i => y i n) :=
    (S.subtype.leftInverse (fun i => y i n)).property
  choose x hx using pre
  let H : Matrix M N K := Matrix.of fun m n => x n m
  refine ⟨H, ?_⟩
  ext i j
  have col : (fun k => A k j) = ∑ n, Q j n • (fun k => y k n) := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (congrFun (hy k) j).symm
  have h := (fixed j).symm.trans (congrArg r col)
  rw [map_sum] at h
  simp only [map_smul, ← hx] at h
  refine (congrFun h i).trans ?_
  rw [Finset.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  change Q j n * P.mulVec (x n) i = (P * H) i n * Q j n
  exact mul_comm _ _

#print axioms factor
end Q484.NeroC
