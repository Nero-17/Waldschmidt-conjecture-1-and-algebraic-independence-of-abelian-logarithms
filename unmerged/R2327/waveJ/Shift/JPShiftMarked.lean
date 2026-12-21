import JPTorSample
import JLShiftRowPower
import JLShiftHeavy
import JPShiftUniformRows
import JPShiftDecayCast

namespace Q484.Main
open Finset Q484.Local

theorem shift_marked_heavy {Row Grid : Type} [Fintype Row] [Fintype Grid]
    [DecidableEq Row] [DecidableEq Grid] {n : ℕ}
    (v : Row ≃ (Fin (n+1) → Grid)) (i : Fin (n+1))
    (L c : ℕ) (B : Finset Grid) :
    (univ.filter (fun x : Fin L → Row =>
      c ≤ (univ.filter (fun j => v (x j) i ∈ B)).card)).card * Fintype.card Grid ^ c ≤
      L.choose c * B.card ^ c * Fintype.card (Fin L → Row) := by
  classical
  let fail := fun x : Fin L → Row => univ.filter (fun j => v (x j) i ∈ B)
  rw [← Finset.card_univ (α := Fin L → Row)]
  apply shift_heavy_card univ fail c (Fintype.card Grid ^ c) (B.card ^ c)
  intro s hs
  let sel : Fin c ≃ ↥s := (Fintype.equivFinOfCardEq
    (show Fintype.card ↥s = c by simpa using hs)).symm
  let e : Fin c ↪ Fin L := sel.toEmbedding.trans (Function.Embedding.subtype _)
  have bound := shift_row_power_bound (fwMarkedSample v e i) B
  rw [Finset.card_univ]
  refine (Nat.mul_le_mul_right _ (Finset.card_le_card ?_)).trans bound
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩
  rw [fwMarkedSample_fst]
  exact (mem_filter.mp ((mem_filter.mp hx).2 (show e j ∈ s from (sel j).property))).2

theorem shift_marked_rows {Row Grid Test : Type} [Fintype Row] [Fintype Grid]
    [Fintype Test] [Nonempty Grid] [DecidableEq Row] [DecidableEq Grid] {n : ℕ}
    (v : Row ≃ (Fin (n+1) → Grid)) (i : Test → Fin (n+1))
    (L c M : ℕ) (B : Test → Finset Grid) (bound : ∀ t, (B t).card ≤ M)
    (risk : (Fintype.card Test : ℝ) * (L : ℝ)^c *
      ((M : ℝ) / Fintype.card Grid)^c < 1 / 3) :
    (∑ t, (univ.filter (fun x : Fin L → Row =>
      c ≤ (univ.filter (fun j => v (x j) (i t) ∈ B t)).card)).card) * 3 <
      Fintype.card (Fin L → Row) := by
  classical
  letI : Nonempty Row := ⟨v.symm (fun _ => Classical.arbitrary Grid)⟩
  let bad := fun t => univ.filter (fun x : Fin L → Row =>
    c ≤ (univ.filter (fun j => v (x j) (i t) ∈ B t)).card)
  have counted := (shift_uniform_rows bad B L c (Fintype.card Grid ^ c) M
    (fun t => shift_marked_heavy v (i t) L c (B t)) bound).2
  have room := Q484.OneEquation.jPShiftDecayBudget (Fintype.card Test)
    L c M (Fintype.card Grid) Fintype.card_pos risk
  by_contra! h
  have h₁ := Nat.mul_le_mul_right (Fintype.card Grid ^ c) h
  have h₂ := Nat.mul_le_mul_right 3 counted
  have h₃ := Nat.mul_lt_mul_of_pos_right room (Fintype.card_pos (α := Fin L → Row))
  change Fintype.card (Fin L → Row) ≤ (∑ t, (bad t).card) * 3 at h
  have lower := Nat.mul_le_mul_right (Fintype.card Grid ^ c) h
  rw [mul_right_comm _ 3] at lower
  rw [mul_right_comm _ 3, mul_comm (Fintype.card Grid ^ c)] at h₃
  exact (not_lt_of_ge (lower.trans h₂)) h₃

end Q484.Main
#print axioms Q484.Main.shift_marked_rows
