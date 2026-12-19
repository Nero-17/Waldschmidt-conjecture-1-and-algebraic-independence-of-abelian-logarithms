import Q484.Crystal.LocalImage23

namespace Q484.Crystal

theorem localFrame23 {K H I J : Type*} [Field K] [AddCommGroup H] [Module K H]
    [Fintype I] (S : Subfield K) (b : Module.Basis I K H) (c : Module.Basis J K H)
    (hbc : ∀ i j, c.repr (b i) j ∈ S) (z : H) (hz : ∀ i, b.repr z i ∈ S)
    (j : J) : c.repr z j ∈ S := by
  classical
  change c.coord j z ∈ S
  rw [← b.sum_repr z, map_sum]
  apply S.sum_mem
  intro i _
  rw [map_smul, smul_eq_mul]
  exact S.mul_mem (hz i) (hbc i j)

#print axioms localFrame23
end Q484.Crystal
