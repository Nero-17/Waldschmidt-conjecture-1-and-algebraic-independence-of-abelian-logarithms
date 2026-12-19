import Q484.Crystal.ExceptionNeroFirstManyAtThreeData

namespace Q484.Crystal.NeroFirstCopy
open Module TensorProduct

theorem localMatrix23 {k K D H I : Type} [Field k] [Field K] [Algebra k K]
    [Field D] [AddCommGroup H] [Module K H] (d : D →+* K)
    (T : I → Type) [∀ l, AddCommGroup (T l)] [∀ l, Module k (T l)]
    (b : Basis (Fin 2) K H) (f : ∀ l, Basis (Fin 2) k (T l))
    (y : ∀ l, H ≃ₗ[K] (K ⊗[k] T l))
    (M : I → Matrix (Fin 2) (Fin 2) D)
    (hy : ∀ l i, y l (b i) = ∑ j, d (M l j i) • (f l).baseChange K j) :
    ∀ l i j, ∃ a : D, d a =
      (LinearMap.toMatrix b ((f l).baseChange K) (y l).toLinearMap).transpose i j := by
  intro l i j
  refine ⟨M l j i, ?_⟩
  rw [Matrix.transpose_apply, LinearMap.toMatrix_apply]
  change d (M l j i) = ((f l).baseChange K).repr (y l (b i)) j
  rw [hy l i]
  fin_cases j <;> simp [Fin.sum_univ_two, Finsupp.single_apply]

#print axioms localMatrix23
end Q484.Crystal.NeroFirstCopy
