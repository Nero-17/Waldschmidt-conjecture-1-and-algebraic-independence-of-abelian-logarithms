import JLShiftHeavy
import JLShiftCommon

namespace Q484.Main
open Finset

theorem avoid_heavy_rows_iff {Sample Row : Type} [Fintype Sample] {L : ℕ}
    (fail : Row → Sample → Finset (Fin L)) (c : ℕ) (x : Sample) :
    (∀ i, x ∉ (univ.filter fun y => c ≤ (fail i y).card)) ↔
      ∀ i, (fail i x).card < c := by
  simp only [mem_filter, mem_univ, true_and, not_le]

theorem choose_common_shift_rows
    {Sample Inc Collision Row : Type} [Fintype Sample] [Nonempty Sample]
    [Fintype Inc] [Fintype Collision] [Fintype Row] {L : ℕ}
    (bad : Inc → Finset Sample) (repeatBad : Collision → Finset Sample)
    (fail : Row → Sample → Finset (Fin L)) (N C D c degree : ℕ)
    (incidence : (∑ i, (bad i).card) * N^2 ≤ Fintype.card Inc * C * Fintype.card Sample)
    (collision : (∑ i, (repeatBad i).card) * N^2 ≤
      Fintype.card Collision * Fintype.card Sample)
    (fixed : ∀ i (s : Finset (Fin L)), s.card = c →
      (univ.filter (fun x => s ⊆ fail i x)).card * D ≤ degree * Fintype.card Sample)
    (sparse : (Fintype.card Inc * C + Fintype.card Collision) * 3 < N^2)
    (decay : Fintype.card Row * (L.choose c * degree) * 3 < D) :
    ∃ x, (∀ i, x ∉ bad i) ∧ (∀ j, x ∉ repeatBad j) ∧
      (∀ i, (fail i x).card < c) := by
  classical
  let heavy := fun i : Row => univ.filter fun x => c ≤ (fail i x).card
  have rows : ∀ i, (heavy i).card * D ≤ L.choose c * degree * Fintype.card Sample := by
    intro i
    have h := shift_heavy_card univ (fail i) c D degree
      (fun s hs => by rw [card_univ]; exact fixed i s hs)
    rw [card_univ] at h
    exact h
  obtain ⟨x,hi,hc,hr⟩ := choose_common_shift_block bad repeatBad heavy N C D
    (L.choose c * degree) incidence collision rows sparse decay
  exact ⟨x,hi,hc,(avoid_heavy_rows_iff fail c x).mp hr⟩

end Q484.Main
#print axioms Q484.Main.choose_common_shift_rows
