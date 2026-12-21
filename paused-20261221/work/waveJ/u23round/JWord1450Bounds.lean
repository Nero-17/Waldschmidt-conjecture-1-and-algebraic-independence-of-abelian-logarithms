import JWord1450Path
namespace Q484.TraceFull
open scoped Classical
variable {X U F A : Type} [Fintype X] [DecidableEq X] [Field F]

theorem word1450_card [Nonempty X] (s : Finset A) (digits : A → List U)
    (m : ℕ) (hlen : ∀ a ∈ s, (digits a).length ≤ m) :
    Fintype.card (Word1450Path X s digits) ≤ 1 + s.card * (Fintype.card X) ^ m := by
  unfold Word1450Path
  rw [Fintype.card_option, Fintype.card_sigma, add_comm]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _a : ↥s, (Fintype.card X) ^ m := by
      apply Finset.sum_le_sum
      intro a _
      rw [Fintype.card_fun, Fintype.card_fin]
      exact Nat.pow_le_pow_right (Fintype.card_pos (α := X)) (hlen a.val a.property)
    _ = s.card * (Fintype.card X) ^ m := by simp

theorem word1450_length_le (s : Finset A) (digits : A → List U)
    (m : ℕ) (hlen : ∀ a ∈ s, (digits a).length ≤ m) (p : Word1450Path X s digits) :
    word1450Length s digits p ≤ m + 2 := by
  cases p with
  | none => change 1 ≤ m + 2; omega
  | some q => exact Nat.add_le_add_right (hlen q.1.val q.1.property) 2

theorem word1450_sample_mem (P : F → Prop) (letters : U → Matrix X X F) (s : Finset A)
    (coeff : A → F) (digits : A → List U) (corr : Matrix X X F)
    (h : ∀ u i j, P (letters u i j)) (h0 : P 0) (h1 : P 1)
    (hc : ∀ a ∈ s, P (coeff a)) (hr : ∀ i j, P (corr i j))
    (i j : X) (p : Word1450Path X s digits) (k : Fin (word1450Length s digits p)) :
    P (word1450Sample letters s coeff digits corr i j p k) := by
  cases p with
  | none => exact hr i j
  | some q =>
    change Fin ((digits q.1.val).length + 1 + 1) at k
    change P ((Fin.cons (coeff q.1.val) (word1450Factor letters (digits q.1.val) i j q.2) :
      Fin ((digits q.1.val).length + 1 + 1) → F) k)
    refine Fin.cases ?_ (fun r => ?_) k
    · simpa only [Fin.cons_zero] using hc q.1.val q.1.property
    · simpa only [Fin.cons_succ] using
        word1450_factor_mem P letters h h0 h1 (digits q.1.val) i j q.2 r
end Q484.TraceFull
