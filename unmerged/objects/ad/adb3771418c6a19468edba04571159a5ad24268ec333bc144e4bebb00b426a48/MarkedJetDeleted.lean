import Q484.Criterion.DiscBadCount
import Q484.HeightFull.ChosenRankAlpha
import Q484.MixedFull.JetRowCosts
namespace Q484.HeightFull
open Q484.Smooth Q484.Criterion Q484.Mixed Finset
open scoped Classical
theorem markedJetDeleted {G T : Type} [AddGroup G] [Fintype G] [Fintype T] [Nonempty T]
    (d J : ℕ) {R : ℝ} (hr : 2^40 ≤ R) (bad : Finset G) (shift : T → G)
    (h : ∀ y, (univ.filter fun a => y + shift a ∈ bad).card * ⌊R⌋₊^40 ≤ Fintype.card T)
    (Φ : Equiv.Perm G) :
    let except := univ.filter fun y => Φ y ∈ bad
    let deleted := Fintype.card (JetIndex d J) * (Fintype.card G / ⌊R⌋₊^40)
    Fintype.card (JetIndex d J) * except.card ≤ deleted ∧
      (deleted:ℝ)*R^31 ≤ Fintype.card (JetIndex d J × G) := by
  intro except deleted
  have hz : except.card * ⌊R⌋₊^40 ≤ Fintype.card G := by
    simpa only [except,not_not] using translatedBadCount (q:=⌊R⌋₊^40) (fun y => y ∉ bad) shift
      (fun y => by simpa only [not_not] using h y) Φ
  have hR : 1 ≤ R := by linarith
  refine ⟨Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le (pow_pos (Nat.floor_pos.mpr hR) _)).mpr hz), ?_⟩
  rw [Fintype.card_prod]
  exact Q484.ReceivingFull.chosen_deleted_alpha _ _ hr
#print axioms markedJetDeleted
end Q484.HeightFull

