import Q484.MixedSlots.ThreeShiftFixedTranslateN7

namespace Q484.MixedSlots
open scoped Classical

variable {B V : Type} {A : B ⊕ Fin 2 → Type} [∀ i, AddCommGroup (A i)]
    {E : V → B ⊕ Fin 2 → Type} [∀ v i, AddCommGroup (E v i)]
    (place : ∀ v i, A i →+ E v i) (base shift : ∀ v i, E v i)

theorem threeShiftMovedCenterN7 (D : ∀ i, Finset (A i))
    (v : V) (l : threeShiftPoleLabelsN7 D) :
    threeShiftPoleCenterN7 D place base v l - shift v l.1 =
      threeShiftPoleCenterN7 D place (fun w i => base w i + shift w i) v l := by
  unfold threeShiftPoleCenterN7
  exact (sub_add_eq_sub_sub _ _ _).symm

theorem threeShiftFixedMovedN7 (moving : ∀ i : B, Finset (A (.inl i)))
    (v : V) (j : Fin 2)
    (p : ↥(threeShiftFixedPolesN7 (A:=A) moving (.inr j))) :
    threeShiftPoleCenterN7 (threeShiftFixedPolesN7 (A:=A) moving) place base v
      ⟨.inr j, p⟩ - shift v (.inr j) = -(base v (.inr j) + shift v (.inr j)) := by
  have hp : p.val = 0 := Finset.mem_singleton.mp p.property
  change place v (.inr j) p.val - base v (.inr j) - shift v (.inr j) = _
  rw [hp, map_zero, ← sub_add_eq_sub_sub, zero_sub]

#print axioms threeShiftMovedCenterN7
#print axioms threeShiftFixedMovedN7
end Q484.MixedSlots
