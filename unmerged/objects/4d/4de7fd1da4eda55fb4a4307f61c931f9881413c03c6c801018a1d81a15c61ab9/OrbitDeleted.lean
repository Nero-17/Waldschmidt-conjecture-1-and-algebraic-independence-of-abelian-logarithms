import Q484.HeightFull.MarkedDeletion
import Q484.HeightFull.OrbitShiftPosition

namespace Q484.Height.MarkedProjection
open Finset
open scoped Classical
noncomputable section
variable {I B : Type} [Fintype I] [AddCommGroup B] {K : I → Type} [∀ i, Fintype (K i)]
local notation "J" => (I ⊕ (Bool × Fin 2))

def orbitDeleted (D : ∀ i, K i → B) : J → Finset B
  | .inl i => insert 0 ((univ.image (D i)) ∪ (univ.image (fun k => -D i k)))
  | .inr _ => {0}

@[simp] theorem orbitDeleted_pure (D : ∀ i, K i → B) (s : Bool) (j : Fin 2) :
    orbitDeleted D (.inr (s,j)) = {0} := rfl

theorem orbitDeleted_mem (D : ∀ i, K i → B) (i : I) (z : B) :
    z ∈ orbitDeleted D (.inl i) ↔ z = 0 ∨ ∃ k, z = D i k ∨ z = -D i k := by
  simp [orbitDeleted,eq_comm,exists_or]

theorem orbitDeleted_card (D : ∀ i, K i → B) :
    (∑ j, (orbitDeleted D j).card) ≤ Fintype.card J + 2 * ∑ i, Fintype.card (K i) := by
  rw [Fintype.sum_sum_type,Fintype.card_sum]
  have h : (∑ i, (orbitDeleted D (.inl i)).card) ≤ ∑ i, (1 + 2 * Fintype.card (K i)) := by
    refine sum_le_sum fun i _ => ?_
    unfold orbitDeleted
    refine (card_insert_le _ _).trans ?_
    have h := card_union_le (univ.image (D i)) (univ.image (fun k => -D i k))
    have h' := h.trans (Nat.add_le_add card_image_le card_image_le)
    rw [card_univ] at h'
    omega
  rw [sum_add_distrib,← mul_sum] at h
  simp only [sum_const,card_univ,smul_eq_mul,mul_one] at h
  have hp : (∑ j : Bool × Fin 2, (orbitDeleted D (.inr j)).card) = Fintype.card (Bool × Fin 2) := by
    simp [orbitDeleted]
  rw [hp]
  omega

theorem orbitDeleted_good (D : ∀ i, K i → B) (Q : I → B) (Y : Bool → Fin 2 → B) :
    (∀ j, combined Q Y j ∉ orbitDeleted D j) ↔ Good Q D ∧ ∀ s i, Y s i ≠ 0 := by
  simp [Sum.forall,Prod.forall,combined,orbitDeleted_mem,Good,not_or]

end
#print axioms orbitDeleted_card
#print axioms orbitDeleted_good
end Q484.Height.MarkedProjection
