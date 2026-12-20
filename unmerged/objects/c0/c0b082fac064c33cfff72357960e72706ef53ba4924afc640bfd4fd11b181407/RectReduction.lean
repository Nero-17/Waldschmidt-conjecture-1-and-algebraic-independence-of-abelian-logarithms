import Q484.Unnumbered.RectSubgroup

namespace Q484.Tensor

def rectLattice (H : ℤ) : AddSubgroup (Fin 3 × Fin 3 → ℤ) where
  carrier := {x | (∀ i j, x (i,j) = x (j,i)) ∧ x (1,1) = H * x (1,2)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    exact ⟨fun i j => congrArg₂ (· + ·) (hx.1 i j) (hy.1 i j),
      by simp only [Pi.add_apply, hx.2, hy.2, mul_add]⟩
  neg_mem' := by
    intro x hx
    exact ⟨fun i j => congrArg Neg.neg (hx.1 i j),
      by simp only [Pi.neg_apply, hx.2, mul_neg]⟩

def rectReduce (N : ℕ) : (Fin 3 × Fin 3 → ℤ) →+ (Fin 3 × Fin 3 → ZMod N) where
  toFun x ij := x ij
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem rectReduction (H : ℤ) (N : ℕ) [NeZero N] :
    (rectLattice H).map (rectReduce N) = rectSpace H N := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨fun i j => congrArg (fun a : ℤ => (a : ZMod N)) (hy.1 i j), ?_⟩
    change (y (1,1) : ZMod N) = H * (y (1,2) : ZMod N)
    rw [hy.2, Int.cast_mul]
  · intro hx
    let y := fun ij : Fin 3 × Fin 3 =>
      if ij = (1,1) then H * (x (1,2)).val else ((x ij).val : ℤ)
    refine ⟨y, ⟨?_, ?_⟩, ?_⟩
    · intro i j
      simp only [y, Prod.mk.injEq, hx.1 i j, and_comm]
    · simp [y]
    · funext ij
      change (y ij : ZMod N) = x ij
      by_cases h : ij = (1,1)
      · subst ij
        simp only [y, if_true, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
        exact hx.2.symm
      · simp [y,h]

theorem rectReduction_index {m N : ℕ} [NeZero m] [NeZero N] (hm : m ∣ N) (H : ℤ) :
    (rectSubgroup hm H ⊔ (rectLattice H).map (rectReduce N)).index = m := by
  rw [rectReduction, rectSpace_index]

#print axioms rectReduction_index
end Q484.Tensor
