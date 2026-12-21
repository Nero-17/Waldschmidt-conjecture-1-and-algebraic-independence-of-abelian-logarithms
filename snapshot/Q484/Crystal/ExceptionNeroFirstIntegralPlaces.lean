import Q484.Crystal.ExceptionNeroFirstManyAlgebraic
namespace Q484.Crystal.NeroFirstCopy
open Module MulOpposite TensorProduct
open scoped Classical
set_option backward.isDefEq.respectTransparency true

noncomputable def firstOriginalEntries {k K V W D : Type} [Field k] [Field K] [Algebra k K]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module K W] [Ring D]
    (b : Basis (Fin 2) k V) (src : W ≃ₗ[K] (K ⊗[k] V))
    (v : Dᵐᵒᵖ →+* Module.End K W) :
    D →+ Matrix (Fin 2) (Fin 2) K where
  toFun a := LinearMap.toMatrix (b.baseChange K) (b.baseChange K)
    (src.toLinearMap.comp ((v (op a)).comp src.symm.toLinearMap))
  map_zero' := by simp
  map_add' := by
    intro a c
    simp only [op_add, map_add, LinearMap.add_comp, LinearMap.comp_add]

theorem firstIntegralPlaces (k : Type) [Field k] {K α D : Type} [Field K] [CharZero K]
    [Algebra k K] [AddCommGroup D] (N : α → D →+ Matrix (Fin 2) (Fin 2) K)
    {S : α → Type} (inc : ∀ i, S i → D)
    (clear : ∀ i d, ∃ n : ℕ, n ≠ 0 ∧ ∃ s, inc i s = n • d) (t : Finset α) :
    periodField k (fun i => Set.range (fun z : S i × Fin 2 × Fin 2 => N i (inc i z.1) z.2.1 z.2.2)) t =
      periodField k (endoEntries (fun i d => N i d)) t := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hit, ⟨⟨s,a,b⟩,rfl⟩⟩ := Set.mem_iUnion.mp hi
    exact IntermediateField.subset_adjoin k _ (Set.mem_iUnion.mpr
      ⟨i, Set.mem_iUnion.mpr ⟨hit, ⟨(inc i s,a,b),rfl⟩⟩⟩)
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hit, ⟨⟨d,a,b⟩,rfl⟩⟩ := Set.mem_iUnion.mp hi
    obtain ⟨n,hn,s,hs⟩ := clear i d
    let L := periodField k (fun i => Set.range (fun z : S i × Fin 2 × Fin 2 =>
      N i (inc i z.1) z.2.1 z.2.2)) t
    have hm : N i (inc i s) a b ∈ L := IntermediateField.subset_adjoin k _
      (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hit, ⟨(s,a,b),rfl⟩⟩⟩)
    rw [hs,map_nsmul,Matrix.smul_apply,nsmul_eq_mul] at hm
    have h := L.mul_mem (L.inv_mem (L.natCast_mem n)) hm
    rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn)] at h
    exact h

#print axioms firstIntegralPlaces
end Q484.Crystal.NeroFirstCopy
