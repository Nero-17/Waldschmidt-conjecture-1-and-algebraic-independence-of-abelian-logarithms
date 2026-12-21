import Q484.Readout.GridComplete

namespace Q484.Mixed
open Q484.Readout Finset
open scoped Classical
noncomputable section

variable {I T : Type} {N : ℕ}

abbrev MixedGridFiber (I T : Type) (N : ℕ) :=
  (T → ZMod N) × (I → T → ZMod N) × (T → I ⊕ T → ZMod N)

def mixedGridProj (x : FullGrid (I ⊕ T) N) : FullGrid I N :=
  (x.1, fun i => x.2.1 (.inl i), fun j i => x.2.2 (.inl j) (.inl i))

def mixedGridSplit (I T : Type) (N : ℕ) :
    FullGrid (I ⊕ T) N ≃ FullGrid I N × MixedGridFiber I T N where
  toFun x := (mixedGridProj x, fun t => x.2.1 (.inr t),
    fun i t => x.2.2 (.inl i) (.inr t), fun t => x.2.2 (.inr t))
  invFun y := (y.1.1, Sum.elim y.1.2.1 y.2.1,
    Sum.elim (fun i => Sum.elim (y.1.2.2 i) (y.2.2.1 i)) y.2.2.2)
  left_inv x := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · funext i
      cases i <;> rfl
    · funext j i
      cases j <;> cases i <;> rfl
  right_inv _ := rfl

def mixedGridFiberEquiv (T : Type) (y : FullGrid I N) :
    {x : FullGrid (I ⊕ T) N // mixedGridProj x = y} ≃ MixedGridFiber I T N where
  toFun x := (mixedGridSplit I T N x.val).2
  invFun z := ⟨(mixedGridSplit I T N).symm (y,z), rfl⟩
  left_inv x := by
    apply Subtype.ext
    change (mixedGridSplit I T N).symm (y, (mixedGridSplit I T N x.val).2) = x.val
    apply (mixedGridSplit I T N).injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext x.property.symm rfl
  right_inv _ := rfl

variable [Fintype I] [Fintype T] [NeZero N]

theorem mixedGrid_bad (T : Type) [Fintype T] (bad : Finset (FullGrid I N))
    {C : ℕ} (hb : bad.card * N^2 ≤ C * Nat.card (FullGrid I N)) :
    ∃ B : Finset (FullGrid (I ⊕ T) N),
      B.card * N^2 ≤ C * Nat.card (FullGrid (I ⊕ T) N) ∧
      ∀ x, x ∈ B ↔ mixedGridProj x ∈ bad := by
  let e := mixedGridSplit I T N
  refine ⟨(bad ×ˢ univ).map e.symm.toEmbedding, ?_, ?_⟩
  · rw [card_map, card_product, card_univ, Nat.card_congr e, Nat.card_prod,
      ← Nat.card_eq_fintype_card, ← mul_assoc C, mul_right_comm]
    exact Nat.mul_le_mul_right _ hb
  · intro x
    constructor
    · intro hx
      obtain ⟨⟨y,z⟩,h,rfl⟩ := mem_map.mp hx
      exact (mem_product.mp h).1
    · intro hx
      exact mem_map.mpr ⟨e x, mem_product.mpr ⟨hx,mem_univ _⟩, e.symm_apply_apply x⟩

end
end Q484.Mixed
