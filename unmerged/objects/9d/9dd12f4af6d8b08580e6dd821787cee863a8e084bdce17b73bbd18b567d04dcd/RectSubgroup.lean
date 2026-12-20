import Q484.Unnumbered.SixCondition

namespace Q484.Tensor
variable {N m : ℕ}

def rectPhi (hm : m ∣ N) (H : ℤ) : (Fin 3 × Fin 3 → ZMod N) →+ ZMod m where
  toFun x := ZMod.castHom hm (ZMod m) (x (1,1) - (H : ZMod N) * x (1,2))
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, mul_add, map_sub, map_add]; abel

def rectSubgroup (hm : m ∣ N) (H : ℤ) := (rectPhi hm H).ker

theorem rectSubgroup_mem (hm : m ∣ N) (H : ℤ) (x : Fin 3 × Fin 3 → ZMod N) :
    x ∈ rectSubgroup hm H ↔
      ZMod.castHom hm (ZMod m) (x (1,1) - (H : ZMod N) * x (1,2)) = 0 := Iff.rfl

theorem rectPhi_surjective [NeZero m] (hm : m ∣ N) (H : ℤ) :
    Function.Surjective (rectPhi hm H) := by
  intro y
  refine ⟨fun ij => if ij = (1,1) then (y.val : ZMod N) else 0, ?_⟩
  change ZMod.castHom hm (ZMod m) (_ - (H : ZMod N) * _) = y
  simp [ZMod.natCast_zmod_val]

theorem rectSubgroup_index [NeZero m] (hm : m ∣ N) (H : ℤ) :
    (rectSubgroup hm H).index = m := by
  unfold rectSubgroup
  rw [AddSubgroup.index_ker, (rectPhi hm H).range_eq_top_of_surjective
    (rectPhi_surjective hm H), AddSubgroup.card_top, Nat.card_eq_fintype_card, ZMod.card]

def rectSpace (H : ℤ) (N : ℕ) : AddSubgroup (Fin 3 × Fin 3 → ZMod N) where
  carrier := {x | (∀ i j, x (i,j) = x (j,i)) ∧ x (1,1) = (H : ZMod N) * x (1,2)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    exact ⟨fun i j => congrArg₂ (· + ·) (hx.1 i j) (hy.1 i j),
      by simp only [Pi.add_apply, hx.2, hy.2, mul_add]⟩
  neg_mem' := by
    intro x hx
    exact ⟨fun i j => congrArg Neg.neg (hx.1 i j),
      by simp only [Pi.neg_apply, hx.2, mul_neg]⟩

theorem rectSpace_le (hm : m ∣ N) (H : ℤ) :
    rectSpace H N ≤ rectSubgroup hm H := by
  intro x hx
  rw [rectSubgroup_mem, hx.2, sub_self, map_zero]

theorem rectSpace_index [NeZero m] (hm : m ∣ N) (H : ℤ) :
    (rectSubgroup hm H ⊔ rectSpace H N).index = m := by
  rw [sup_eq_left.mpr (rectSpace_le hm H), rectSubgroup_index]

#print axioms rectSpace_index
end Q484.Tensor
