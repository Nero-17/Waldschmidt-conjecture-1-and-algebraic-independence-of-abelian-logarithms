import Q484.MixedSlots.ThreeShiftCommonN6
import Q484.ExtensionsFull.CorrectionRank

namespace Q484.JointCrystal
open Q484.ExtensionsFull Q484.Local Q484.MovingCompare Q484.Upper
open scoped Classical
set_option maxHeartbeats 1800000

theorem pairRightFixN6 {J G H Δ K T V W : Type}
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
    (raw ideal : V → W → Matrix (J × Multiplicative G) (J × Multiplicative G) K)
    (hrank : ∀ v w, (raw v w - ideal v w).rank ≤ Fintype.card J *
      (Finset.univ.filter fun y => ¬ accept (v,w) (perm (v,w) y)).card)
    (hl : ((1-left).rank:ℝ)*R^31 ≤ (Fintype.card (J × Multiplicative G):ℝ)*(2*(c:ℝ)))
    (hs : 2+2*(c:ℝ)+4*(d:ℝ) ≤ R) :
    let corr := sumGrid idx (fun i => reindexedCorrection (Equiv.refl _) (rows i))
    let bad := fun v w => Fintype.card J *
      (Finset.univ.filter fun y => ¬ accept (v,w) (perm (v,w) y)).card
    let size := Fintype.card (J × Multiplicative G)
    let lift := fun v w => ideal v w - left * raw v w * corr
    Fintype.card H * n ≤ 2 * ∑ i, t i ∧
    (size / n) * n ≤ size ∧
    (∀ v w, bad v w ≤ size / n) ∧
    ((size / n : ℕ):ℝ)*R^31 ≤ size ∧
    ((1-corr).rank:ℝ)*R^31 ≤ (size:ℝ)*(2*(d:ℝ)) ∧
    (∀ v w, ((lift v w).rank:ℝ)*R^31 ≤ ((size / n : ℕ):ℝ)*R^31 +
      (size:ℝ)*(2*(c:ℝ)+2*(d:ℝ))) ∧
    ∀ v w, ((size / n + (lift v w).rank + (1-corr).rank : ℕ):ℝ)*R^31 ≤
      (size:ℝ)*R := by
  intro corr bad size lift
  apply Q484.MixedSlots.threeShiftCommonN6 idx rows hR hn hq width accept shift perm sparse left lift hl hs
  intro v w
  have eq : lift v w = -(raw v w - ideal v w) + (1-left) * raw v w +
      (left * raw v w) * (1-corr) := by
    unfold lift
    noncomm_ring
  rw [eq]
  refine (Matrix.rank_add_le _ _).trans (Nat.add_le_add
    ((Matrix.rank_add_le _ _).trans (Nat.add_le_add ?_ (Matrix.rank_mul_le_left _ _)))
    (Matrix.rank_mul_le_right _ _))
  rw [Matrix.rank_neg]
  exact hrank v w
#print axioms pairRightFixN6
end Q484.JointCrystal
