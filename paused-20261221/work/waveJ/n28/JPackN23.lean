import N23Differential

namespace Q484.CrystalFull

theorem n23_differential_projection {k : Type*} [Field k] [CharP k 2]
    (x y : k) (trace : x + y = 1) (degree : x * y = 0) :
    ∃ m : ℕ, m ≤ 1 ∧
      ∀ v : Fin 2 → k,
        (Matrix.diagonal ![x,y] + (m : Matrix (Fin 2) (Fin 2) k)).mulVec v =
          ![0,v 1] := by
  obtain ⟨m,hm,hx,hy⟩ := n23_exceptional_translate x y trace degree
  refine ⟨m,hm,fun v => ?_⟩
  have hm' : (m : Matrix (Fin 2) (Fin 2) k) = (m : k) • (1 : Matrix (Fin 2) (Fin 2) k) := by
    rw [Nat.cast_smul_eq_nsmul, nsmul_one]
  rw [hm']
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply,
      Matrix.one_apply, hx, hy]

end Q484.CrystalFull
