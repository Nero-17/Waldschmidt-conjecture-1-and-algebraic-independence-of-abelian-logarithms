import Q484.Compression.OrbitWordRank

namespace Q484.Compression
open Q484.Tensor

variable {X H A I L : Type*} [Fintype X] [DecidableEq X]
    [Fintype H] [DecidableEq H] [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I]

set_option maxHeartbeats 900000 in
theorem station_rank_budget (i : Matrix ((H × A) × I) X ℂ)
    (p : Matrix X ((H × A) × I) ℂ) (hp : p * i = 1)
    (V : L → Matrix X X ℂ) (M : L → A → Matrix H H ℂ)
    (terms : List (ℂ × List L)) (C : Matrix X X ℂ)
    (R d r : ℕ) (hn : terms.length ≤ 3 * R)
    (hl : ∀ t ∈ terms, t.2.length ≤ d)
    (hr : ∀ l, (i * V l * p - repeatedBlock I (Matrix.blockDiagonal (M l))).rank ≤ r) :
    (i * (station V terms + C) * p -
      repeatedBlock I (Matrix.blockDiagonal (fun a => station (fun l => M l a) terms))).rank ≤
      C.rank + 3 * R * ((Fintype.card ((H × A) × I) - Fintype.card X) + d * r) := by
  have bound := station_compression i p hp V M terms C
  rw [rank_projection_sub_one i p hp] at bound
  refine bound.trans (Nat.add_le_add le_rfl (le_trans ?_ (Nat.mul_le_mul_right _ hn)))
  clear bound hn
  have word (w : List L) :
      (w.map fun l => (i * V l * p - repeatedBlock I (Matrix.blockDiagonal (M l))).rank).sum ≤
        w.length * r := by
    induction w with
    | nil => simp
    | cons l w ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      rw [Nat.add_comm (w.length * r)]
      exact Nat.add_le_add (hr l) ih
  induction terms with
  | nil => simp
  | cons t ts ih =>
    have tail := ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))
    have ht := (word t.2).trans (Nat.mul_le_mul_right r (hl t (by simp)))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    rw [add_add_add_comm, Nat.add_comm (ts.length * _)]
    refine Nat.add_le_add (Nat.add_le_add ?_ ht) tail
    split <;> omega

end Q484.Compression
