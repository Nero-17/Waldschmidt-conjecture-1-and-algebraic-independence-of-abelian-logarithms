import Mathlib.Analysis.InnerProductSpace.Basic

namespace Q484.PackSeven
open scoped InnerProductSpace

/- N6Kodaira 回接 n6CreationJet 的 adj 参数。D、A 待取实际微分及形式伴随，
   L、partition 待由局部框架的有限单位分解提供，localAdj 待代入各图加权
   分部积分等式。第二项只消去交换子总和。annihilation、rel 仍须原核心证明，
   实际框架到位后在原调用处复验。 -/
theorem n6LocalizationSumAdjoint {I E α : Type*} [Fintype α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D A : I → E →ₗ[ℝ] E) (L : α → E →ₗ[ℝ] E)
    (partition : ∀ u, ∑ k, L k u = u)
    (localAdj : ∀ k i u v, ⟪D i (L k u), v⟫_ℝ = ⟪L k u, A i v⟫_ℝ) :
    (∀ i u v, ⟪D i u, v⟫_ℝ = ⟪u, A i v⟫_ℝ) ∧
    ∀ i u, ∑ k, (D i (L k u) - L k (D i u)) = 0 := by
  constructor
  · intro i u v
    have eq := Finset.sum_congr (rfl : (Finset.univ : Finset α) = Finset.univ)
      (fun k _ => localAdj k i u v)
    rw [← sum_inner, ← sum_inner, ← map_sum, partition] at eq
    exact eq
  · intro i u
    rw [Finset.sum_sub_distrib, ← map_sum, partition, partition, sub_self]

#print axioms n6LocalizationSumAdjoint
end Q484.PackSeven
