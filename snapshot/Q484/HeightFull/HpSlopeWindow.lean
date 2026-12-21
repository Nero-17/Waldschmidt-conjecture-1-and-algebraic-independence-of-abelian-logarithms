import Q484.HeightFull.HpWindowBall
import Q484.HeightFull.MarkedUnitSlopeWindow
namespace Q484.Height
open Q484.Crystal Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
    (e : Fin d ≃ Col I (PairIndex I))
local notation "Rows" => (Fin d → ZMod N)
local notation "J" => (I ⊕ (Bool × Fin 2))
local notation "A" => (ZMod N × ZMod N)
variable {B E U : Type} [AddCommGroup B] [AddCommGroup E] [AddCommGroup U]
  (Q : E) (basis : killedBy N E ≃+ TorsionCoords I N)
  (β : killedBy N U ≃+ ZMod N × ZMod N) (b : killedBy N B ≃+ ZMod N × ZMod N)
  (p : E →+ (I → B)) (t : U →+ B)
  (row : ∀ z, (basis z).1 = coordinateKilledBy N I b (torsionProjection N p z))
open MarkedProjection

open MarkedUnit
variable {M : I → Type} [∀ i, Fintype (M i)] (q : ∀ i, M i → B)
  (aux : ∀ i, M i → Fin 3 → B)

def hpSlopeWindow : J → Finset B
  | .inl i => insert 0 (univ.biUnion fun k => slopeWindow (q i k) (aux i k))
  | .inr _ => {0}

theorem hpSlopeWindowZero (j : J) : 0 ∈ hpSlopeWindow q aux j := by
  cases j <;> simp [hpSlopeWindow]

theorem hpSlopeWindowSub (i : I) (k : M i) :
    slopeWindow (q i k) (aux i k) ⊆ hpSlopeWindow q aux (.inl i) := by
  intro x hx
  exact mem_insert_of_mem (mem_biUnion.mpr ⟨k,mem_univ _,hx⟩)

theorem hpSlopeCard (z : B) (a : Fin 3 → B) : (slopeWindow z a).card ≤ 15 := by
  unfold slopeWindow
  refine (card_union_le _ _).trans (Nat.add_le_add (show _ ≤ 3 from ?_) (show _ ≤ 12 from ?_))
  · exact (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)))
  · refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _i : Fin 3, (4 : ℕ) := by
        refine sum_le_sum fun i _ => ?_
        exact (card_insert_le _ _).trans (Nat.succ_le_succ
          ((card_insert_le _ _).trans (Nat.succ_le_succ
            ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)))))
      _ = 12 := by simp

theorem hpSlopeWindowCard :
    (∑ j, (hpSlopeWindow q aux j).card) ≤ Fintype.card J + 15 * ∑ i, Fintype.card (M i) := by
  rw [Fintype.sum_sum_type,Fintype.card_sum]
  have h : (∑ i, (hpSlopeWindow q aux (.inl i)).card) ≤ ∑ i, (1 + 15 * Fintype.card (M i)) := by
    refine sum_le_sum fun i _ => ?_
    unfold hpSlopeWindow
    refine (card_insert_le _ _).trans ?_
    rw [Nat.add_comm 1]
    refine Nat.add_le_add (card_biUnion_le.trans ?_) le_rfl
    calc
      _ ≤ ∑ _k : M i, (15 : ℕ) := sum_le_sum fun k _ => hpSlopeCard _ _
      _ = _ := by simp [Nat.mul_comm]
  rw [sum_add_distrib,← mul_sum] at h
  simp only [sum_const,card_univ,smul_eq_mul,mul_one] at h
  have hp : (∑ j : Bool × Fin 2, (hpSlopeWindow q aux (.inr j)).card) = Fintype.card (Bool × Fin 2) := by
    simp [hpSlopeWindow]
  rw [hp]
  omega

include row in
theorem hpSlopeWindowRate {L : Type} (recv : Finset L) (ht : Function.Injective t)
    (H : L → AddSubgroup B) (hN : ∀ w ∈ recv, ∀ z ∈ H w, N • z = 0 → z = 0)
    {δ : ℝ} (hd : δ ≤ 1) (hn : Fintype.card J + 15 * ∑ i, Fintype.card (M i) ≤ N) :
    ∀ w ∈ recv, ∀ x, (univ.filter fun a : J → A =>
      x + orbitShiftRow e a ∈ hpWindowBallBad e Q basis β p t (hpSlopeWindow q aux) (H w)).card * ⌊(N:ℝ)^δ⌋₊ ≤
      Fintype.card (J → A) := by
  exact hpWindowBallRate e Q basis β b p t row (hpSlopeWindow q aux) recv ht H hN hd
    ((hpSlopeWindowCard q aux).trans hn)

#print axioms hpSlopeWindowRate
end
end Q484.Height
