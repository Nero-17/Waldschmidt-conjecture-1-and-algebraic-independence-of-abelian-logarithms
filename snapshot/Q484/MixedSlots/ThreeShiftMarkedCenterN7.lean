import Q484.MixedSlots.ThreeShiftFixedDenN7
namespace Q484.MixedSlots
open scoped Classical
theorem threeShiftMarkedCenterN7 {B V T : Type}
    {A : B ⊕ Fin 2 → Type} [∀ i, AddCommGroup (A i)]
    {E : V → B ⊕ Fin 2 → Type} [∀ v i, AddCommGroup (E v i)]
    (moving : ∀ i : B, Finset (A (.inl i))) (origin : ∀ i, 0 ∈ moving i)
    (place : ∀ v i, A i →+ E v i) (base : ∀ v i, E v i)
    (v : V) (q : ∀ i, ℂ →+ E v i) (P : T) (markB : B → T → ℂ)
    (hm : ∀ i, base v (.inl i) = q (.inl i) (markB i P))
    (hf : ∀ i, base v (.inr i) = 0) :
    let D := threeShiftFixedPolesN7 (A:=A) moving
    let b : B ⊕ Fin 2 → ℂ := Sum.elim (fun i => markB i P) (fun _ => 0)
    ∀ i : B ⊕ Fin 2, ∃ l : ↥(D i), l.val = 0 ∧
      threeShiftPoleCenterN7 D place base v ⟨i,l⟩ = -(q i (b i)) := by
  intro D b i
  have h : (0 : A i) ∈ D i := by
    cases i with
    | inl j => exact origin j
    | inr j => exact Finset.mem_singleton_self _
  refine ⟨⟨0,h⟩,rfl,?_⟩
  change place v i 0 - base v i = -(q i (b i))
  rw [map_zero,zero_sub]
  cases i with
  | inl j => exact congrArg Neg.neg (hm j)
  | inr j => simp [hf,b]
#print axioms threeShiftMarkedCenterN7
end Q484.MixedSlots
