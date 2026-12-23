import Q484.Smooth.JetLayers

namespace Q484.Sampling
open Q484.Smooth

theorem shiftU5MonomialCard (q J : ℕ) (hJ : 1 ≤ J) :
    Nat.card {a : Fin q → ℕ // (∑ i, a i) < J} = (J - 1 + q).choose q := by
  change Nat.card (JetIndex q J) = _
  rw [Nat.card_eq_fintype_card, ← jetIndices_card_eq]
  cases q with
  | zero => simp [jetIndices, show J ≠ 0 by omega]
  | succ q =>
    rw [jetIndices_card _ _ (Nat.succ_pos _),
      show J + q.succ - 1 = J - 1 + q.succ by omega]

theorem shiftU5MonomialCardOne (q : ℕ) :
    Nat.card {a : Fin q → ℕ // (∑ i, a i) < 1} = 1 := by
  simpa using shiftU5MonomialCard q 1 le_rfl

end Q484.Sampling
