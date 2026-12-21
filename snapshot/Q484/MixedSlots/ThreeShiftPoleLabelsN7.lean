import Q484.MixedSlots.ThreeShiftLocalHitN7

namespace Q484.MixedSlots
open scoped Classical
noncomputable section

variable {B : Type} [Fintype B] {E : B → Type} [∀ i, AddCommGroup (E i)]
  (D : ∀ i, Finset (E i))

abbrev threeShiftPoleLabelsN7 := Σ i : B, ↥(D i)

theorem threeShiftPoleCardN7 :
    Fintype.card (threeShiftPoleLabelsN7 D) = ∑ i, (D i).card := by
  simp [threeShiftPoleLabelsN7, Fintype.card_sigma]

def threeShiftPoleCenterN7 {V : Type} {P : V → B → Type}
    [∀ v i, AddCommGroup (P v i)] (embed : ∀ v i, E i →+ P v i)
    (base : ∀ v i, P v i) (v : V) (l : threeShiftPoleLabelsN7 D) : P v l.1 :=
  embed v l.1 l.2.val - base v l.1

theorem threeShiftPoleDifferenceN7 {V : Type} {P : V → B → Type}
    [∀ v i, AddCommGroup (P v i)] (embed : ∀ v i, E i →+ P v i)
    (base : ∀ v i, P v i) (v : V) (l : threeShiftPoleLabelsN7 D) (y : P v l.1) :
    y - threeShiftPoleCenterN7 D embed base v l =
      (base v l.1 + y) - embed v l.1 l.2.val := by
  unfold threeShiftPoleCenterN7
  abel

theorem threeShiftPoleOriginCardN7 :
    Fintype.card (threeShiftPoleLabelsN7 (fun i : B => ({0} : Finset (E i)))) =
      Fintype.card B := by
  rw [threeShiftPoleCardN7]
  simp

#print axioms threeShiftPoleCardN7
#print axioms threeShiftPoleDifferenceN7
#print axioms threeShiftPoleOriginCardN7
end
end Q484.MixedSlots
