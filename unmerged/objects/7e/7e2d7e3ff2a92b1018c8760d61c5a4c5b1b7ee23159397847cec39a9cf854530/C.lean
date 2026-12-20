import Q484.Crystal.ExceptionFourMultiplicityLift

namespace Q484.NeroC

variable {K I J M N : Type} [Field K] [Fintype I] [Fintype J] [Fintype M] [Fintype N]
    [DecidableEq I] [DecidableEq J] [DecidableEq M] [DecidableEq N]

theorem factor (P : Matrix I M K) (Q : Matrix J N K) (A : Matrix I J K)
    (hc : ∀ j, ∃ x, P.mulVec x = fun i => A i j)
    (hr : ∀ i, ∃ y, Q.mulVec y = fun j => A i j) :
    ∃ H : Matrix M N K, A = P * H * Q.transpose := by
  classical
  choose b hb using hr
  let B : Matrix I N K := Matrix.of b
  have hB : B * Q.transpose = A := by
    ext i j
    change (∑ n, b i n * Q j n) = A i j
    calc
      _ = ∑ n, Q j n * b i n := Finset.sum_congr rfl fun n _ => mul_comm _ _
      _ = A i j := congrFun (hb i) j
  let p := P.mulVecLin
  have onto : Function.Surjective p.rangeRestrict := by
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  obtain ⟨s, hs⟩ := p.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr onto)
  obtain ⟨q, hq⟩ := p.range.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let R := s.comp q
  have hA : P * (R.toMatrix' * A) = A := by
    ext i j
    let z : p.range := ⟨fun i => A i j, hc j⟩
    have hqz : q (fun i => A i j) = z := DFunLike.congr_fun hq z
    have hsz : p.rangeRestrict (s z) = z := DFunLike.congr_fun hs z
    have he : p (R.toMatrix'.toLin' (fun i => A i j)) = fun i => A i j := by
      rw [Matrix.toLin'_toMatrix']
      change p (s (q (fun i => A i j))) = _
      rw [hqz]
      exact congrArg Subtype.val hsz
    exact congrFun he i
  refine ⟨R.toMatrix' * B, hA.symm.trans ?_⟩
  rw [Matrix.mul_assoc P (R.toMatrix' * B), Matrix.mul_assoc R.toMatrix' B, hB]

#print axioms factor
end Q484.NeroC
