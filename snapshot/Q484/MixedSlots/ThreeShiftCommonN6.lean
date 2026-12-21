import Q484.Katz.ActualCorrection22
import Q484.ExtensionsFull.CorrectionRank

namespace Q484.MixedSlots
open Q484.ExtensionsFull Q484.Local Q484.MovingCompare Q484.Upper
open scoped Classical
set_option maxHeartbeats 1800000

theorem threeShiftCommonN6 {J G H Δ K T V W : Type}
    [Fintype J] [DecidableEq J] [AddGroup G] [Fintype G] [DecidableEq G]
    [Fintype H] [DecidableEq H] [Fintype Δ] [DecidableEq Δ] [Field K]
    [Fintype T] [Nonempty T] {n q c d : ℕ} {R : ℝ} {t : H → ℕ}
    (idx : (J × Multiplicative G) ≃ Σ i, Fin (t i) × Δ)
    (rows : ∀ i, Matrix (Fin d) (Fin (t i)) K)
    (hR : 1 ≤ R) (hn : R^31 ≤ (n:ℝ)) (hq : n ≤ q)
    (width : ∀ i, n ≤ 2*t i)
    (accept : V × W → G → Prop) (shift : T → G) (perm : V × W → Equiv.Perm G)
    (sparse : ∀ v y, (Finset.univ.filter fun a => ¬ accept v (y + shift a)).card*q ≤ Fintype.card T)
    (left : Matrix (J × Multiplicative G) (J × Multiplicative G) K)
    (lift : V → W → Matrix (J × Multiplicative G) (J × Multiplicative G) K)
    (hl : ((1-left).rank:ℝ)*R^31 ≤ (Fintype.card (J × Multiplicative G):ℝ)*(2*(c:ℝ)))
    (hs : 2+2*(c:ℝ)+4*(d:ℝ) ≤ R) :
    let corr := sumGrid idx (fun i => reindexedCorrection (Equiv.refl _) (rows i))
    let bad := fun v w => Fintype.card J *
      (Finset.univ.filter fun y => ¬ accept (v,w) (perm (v,w) y)).card
    let size := Fintype.card (J × Multiplicative G)
    (∀ v w, (lift v w).rank ≤ bad v w + (1-left).rank + (1-corr).rank) →
    Fintype.card H * n ≤ 2 * ∑ i, t i ∧
    (size / n) * n ≤ size ∧
    (∀ v w, bad v w ≤ size / n) ∧
    ((size / n : ℕ):ℝ)*R^31 ≤ size ∧
    ((1-corr).rank:ℝ)*R^31 ≤ (size:ℝ)*(2*(d:ℝ)) ∧
    (∀ v w, ((lift v w).rank:ℝ)*R^31 ≤ ((size / n : ℕ):ℝ)*R^31 +
      (size:ℝ)*(2*(c:ℝ)+2*(d:ℝ))) ∧
    ∀ v w, ((size / n + (lift v w).rank + (1-corr).rank : ℕ):ℝ)*R^31 ≤
      (size:ℝ)*R := by
  intro corr bad size rank
  have hg : Fintype.card H * n ≤ 2 * ∑ i, t i := by
    simpa [Finset.mul_sum] using
      (Finset.sum_le_sum (s := Finset.univ) (fun i _ => width i))
  have hp : 0 < n := by
    have hr : 0 < R := lt_of_lt_of_le zero_lt_one hR
    exact_mod_cast (lt_of_lt_of_le (pow_pos hr 31) hn)
  have hb : ∀ v w, bad v w ≤ size / n := by
    intro v w
    apply (Nat.le_div_iff_mul_le hp).2
    unfold bad size
    rw [mul_assoc, Fintype.card_prod]
    exact Nat.mul_le_mul_left _ (correctionBadCount hq accept shift perm sparse (v,w))
  have hd : ((size / n : ℕ):ℝ)*R^31 ≤ size := by
    apply le_trans (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _))
    exact_mod_cast Nat.div_mul_le_self size n
  refine ⟨hg, Nat.div_mul_le_self size n, hb, hd, ?_⟩
  exact Q484.Katz.actualCorrection22 idx rows hR hn hg left lift hl hd hs
    (fun v w => (rank v w).trans (Nat.add_le_add
      (Nat.add_le_add (hb v w) le_rfl) le_rfl))

#print axioms threeShiftCommonN6
end Q484.MixedSlots
