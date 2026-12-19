import Q484.Crystal.LocalInv23

namespace Q484.Crystal.NeroFirstCopy

theorem localConjugate23 {K : Type*} [Field K] (S : Subfield K)
    (A U : Matrix (Fin 2) (Fin 2) K) (hA : ∀ i j, A i j ∈ S)
    (hU : ∀ i j, U i j ∈ S) (hdet : U.det = 1) :
    (∀ i j, (U⁻¹ * A * U) i j ∈ S) ∧ (∀ i j, (U * A * U⁻¹) i j ∈ S) := by
  have mul {B C : Matrix (Fin 2) (Fin 2) K}
      (hb : ∀ i j, B i j ∈ S) (hc : ∀ i j, C i j ∈ S) :
      ∀ i j, (B * C) i j ∈ S := by
    intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact S.add_mem (S.mul_mem (hb i 0) (hc 0 j)) (S.mul_mem (hb i 1) (hc 1 j))
  have hi := localInv23 S U hU hdet
  exact ⟨mul (mul hi hA) hU, mul (mul hU hA) hi⟩

#print axioms localConjugate23
end Q484.Crystal.NeroFirstCopy
