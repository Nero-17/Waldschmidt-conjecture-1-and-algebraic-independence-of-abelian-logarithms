import Q484.MixedSlots.ThreeShiftFixedDenN7
namespace Q484.MixedSlots
open scoped Classical
theorem threeShiftBareCenterN7 {B V : Type}
    {A : B ⊕ Fin 2 → Type} [∀ i, AddCommGroup (A i)]
    {E : V → B ⊕ Fin 2 → Type} [∀ v i, AddCommGroup (E v i)]
    (moving : ∀ i : B, Finset (A (.inl i))) (P : ∀ i : B, A (.inl i))
    (marked : ∀ i, P i ∈ moving i)
    (place : ∀ v i, A i →+ E v i) (base : ∀ v i, E v i)
    (hm : ∀ v i, base v (.inl i) = place v (.inl i) (P i))
    (hf : ∀ v i, base v (.inr i) = 0) :
    let D := threeShiftFixedPolesN7 (A:=A) moving
    ∀ i : B ⊕ Fin 2, ∃ l : ↥(D i), ∀ v,
      threeShiftPoleCenterN7 D place base v ⟨i,l⟩ = 0 := by
  intro D i
  cases i with
  | inl j =>
    refine ⟨⟨P j,marked j⟩,fun v => ?_⟩
    change place v (.inl j) (P j) - base v (.inl j) = 0
    rw [hm,sub_self]
  | inr j =>
    refine ⟨⟨0,Finset.mem_singleton_self _⟩,fun v => ?_⟩
    change place v (.inr j) 0 - base v (.inr j) = 0
    rw [map_zero,hf,sub_self]

theorem threeShiftBareCardN7 {B : Type} [Fintype B]
    {A : B → Type} [∀ i, AddCommGroup (A i)]
    (P : ∀ i, A i) :
    (∑ i : B, ({0,P i} : Finset (A i)).card) + 2 ≤ 2 * Fintype.card B + 2 := by
  have bound (i : B) : ({0,P i} : Finset (A i)).card ≤ 2 := by
    by_cases h : P i = 0
    · simp [h]
    · simp [Ne.symm h]
  simpa [mul_comm] using Nat.add_le_add_right
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)) 2
#print axioms threeShiftBareCenterN7
#print axioms threeShiftBareCardN7
end Q484.MixedSlots
