import Q484.HeightFull.OrbitShiftSelect
import Q484.Local.TranslationFiber
namespace Q484.Height
open Finset Q484.Local
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
    (e : Fin d ≃ Q484.Crystal.Col I (PairIndex I))
local notation "Rows" => (Fin d → ZMod N)
local notation "J" => (I ⊕ (Bool × Fin 2))
local notation "A" => (ZMod N × ZMod N)

theorem orbitShiftRate (bad : Finset Rows) (x : Rows) (q : ℕ)
    (loci : J → Finset A) (rate : (∑ j, (loci j).card) * q ≤ N^2)
    (cover : ∀ a : J → A, x + orbitShiftRow e a ∈ bad →
      ∃ j, orbitShiftPair e j (x+orbitShiftRow e a) ∈ loci j) :
    (univ.filter fun a : J → A => x + orbitShiftRow e a ∈ bad).card * q ≤ Fintype.card (J → A) := by
  let s := fun j => (loci j).map (Equiv.addLeft (orbitShiftPair e j x)).symm.toEmbedding
  let z := fun j => univ.filter fun a : J → A => a j ∈ s j
  have sub : (univ.filter fun a : J → A => x + orbitShiftRow e a ∈ bad) ⊆ univ.biUnion z := by
    intro a h
    obtain ⟨j,hj⟩ := cover a (mem_filter.mp h).2
    have hadd : orbitShiftPair e j (x+orbitShiftRow e a) =
        orbitShiftPair e j x + orbitShiftPair e j (orbitShiftRow e a) := by
      cases j <;> rfl
    rw [hadd,orbitShiftRow_read] at hj
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,
      mem_map.mpr ⟨_,hj,(Equiv.addLeft (orbitShiftPair e j x)).symm_apply_apply _⟩⟩⟩
  have hh (j : J) : (z j).card ≤ (loci j).card * Fintype.card A ^ (Fintype.card J - 1) := by
    simpa only [z,s,card_map] using product_fiber_count j (s j)
  have ht := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum (fun j _ => hh j)))
  rw [← Finset.sum_mul] at ht
  refine (Nat.mul_le_mul_right q ht).trans ?_
  rw [Nat.mul_right_comm,Fintype.card_fun]
  have hp : 0 < Fintype.card J := Fintype.card_pos
  have ha : N^2 = Fintype.card A := by simp [ZMod.card,pow_two]
  rw [ha] at rate
  refine (Nat.mul_le_mul_right _ rate).trans ?_
  rw [← pow_succ',Nat.sub_add_cancel hp]

theorem orbitShiftForbidden {B : Type} (bad : Finset Rows) (x : Rows)
    (pos : J → A → B) (hinj : ∀ j, Function.Injective (pos j))
    (poles : J → Finset B)
    (cover : ∀ y : Rows, y (e.symm .scalar) = 0 → (∀ j, y (e.symm (.center j)) = 0) →
      x+y ∈ bad → ∃ j, pos j (orbitShiftPair e j (x+y)) ∈ poles j) :
    ∃ loci : J → Finset A, (∑ j, (loci j).card) ≤ ∑ j, (poles j).card ∧
      ∀ y : Rows, y (e.symm .scalar) = 0 → (∀ j, y (e.symm (.center j)) = 0) →
        x+y ∈ bad → ∃ j, orbitShiftPair e j (x+y) ∈ loci j := by
  let loci := fun j => univ.filter fun a : A => pos j a ∈ poles j
  refine ⟨loci,sum_le_sum ?_,?_⟩
  · intro j _
    exact card_le_card_of_injOn (pos j) (fun a h => (mem_filter.mp h).2) (hinj j).injOn
  intro y hy hz hb
  obtain ⟨j,hj⟩ := cover y hy hz hb
  exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩

theorem orbitShiftReceive {B : Type} (bad : Finset Rows) (x : Rows)
    (pos : J → A → B) (hinj : ∀ j, Function.Injective (pos j))
    (poles : J → Finset B) {q : ℕ} (rate : (∑ j, (poles j).card)*q ≤ N^2)
    (cover : ∀ y : Rows, y (e.symm .scalar) = 0 → (∀ j, y (e.symm (.center j)) = 0) →
      x+y ∈ bad → ∃ j, pos j (orbitShiftPair e j (x+y)) ∈ poles j) :
    (univ.filter fun a : J → A => x + orbitShiftRow e a ∈ bad).card * q ≤ Fintype.card (J → A) := by
  obtain ⟨loci,hl,hc⟩ := orbitShiftForbidden e bad x pos hinj poles cover
  exact orbitShiftRate e bad x q loci ((Nat.mul_le_mul_right _ hl).trans rate)
    (fun a => hc _ (by simp [orbitShiftRow]) (by simp [orbitShiftRow]))

end
#print axioms orbitShiftRate
#print axioms orbitShiftForbidden
#print axioms orbitShiftReceive
end Q484.Height

