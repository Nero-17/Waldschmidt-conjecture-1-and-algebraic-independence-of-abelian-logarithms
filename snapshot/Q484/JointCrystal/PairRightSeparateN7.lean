import Q484.Katz.ActualCorrection22
import Q484.Tensor.Rank

namespace Q484.JointCrystal
open Q484.Local Q484.MovingCompare Q484.Upper
open scoped Classical
set_option maxHeartbeats 2200000

theorem pairRightSeparateN7 {I G D K V U B : Type} [Field K] [Fintype I] [DecidableEq I]
    [Fintype G] [DecidableEq G] [Fintype D] [DecidableEq D] [Fintype B]
    {X : B → Type} [∀ b, Fintype (X b)] [∀ b, DecidableEq (X b)]
    {n c d deleted : ℕ} {R : ℝ} {t : G → ℕ}
    (idx : I ≃ Σ g, Fin (t g) × D)
    (rows : ∀ g, Matrix (Fin d) (Fin (t g)) K)
    (hR : 1 ≤ R) (hn : R^31 ≤ (n:ℝ)) (hg : Fintype.card G * n ≤ 2 * ∑ g, t g)
    (incl : ∀ b, Matrix I (X b) K) (proj : ∀ b, Matrix (X b) I K)
    (ideal raw : V → U → ∀ b, Matrix (X b) (X b) K)
    (loss : V → U → B → ℕ)
    (localRank : ∀ v u b, (ideal v u b - raw v u b).rank ≤ loss v u b)
    (total : ∀ v u, ∑ b, loss v u b ≤ deleted)
    (left : Matrix I I K)
    (hl : ((1-left).rank:ℝ)*R^31 ≤ (Fintype.card I:ℝ)*(2*(c:ℝ)))
    (hd : (deleted:ℝ)*R^31 ≤ Fintype.card I)
    (hs : 2+2*(c:ℝ)+4*(d:ℝ) ≤ R) :
    let corr := sumGrid idx (fun g => reindexedCorrection (Equiv.refl _) (rows g))
    let target := fun v u => ∑ b, incl b * ideal v u b * proj b
    let assembled := fun v u => ∑ b, incl b * raw v u b * proj b
    let lift := fun v u => target v u - left * assembled v u * corr
    (∀ v u, (target v u - assembled v u).rank ≤ deleted) ∧
    ((1-corr).rank:ℝ)*R^31 ≤ (Fintype.card I:ℝ)*(2*(d:ℝ)) ∧
    (∀ v u, ((lift v u).rank:ℝ)*R^31 ≤ (deleted:ℝ)*R^31 +
      (Fintype.card I:ℝ)*(2*(c:ℝ)+2*(d:ℝ))) ∧
    ∀ v u, ((deleted + (lift v u).rank + (1-corr).rank : ℕ):ℝ)*R^31 ≤
      (Fintype.card I:ℝ)*R := by
  intro corr target assembled lift
  have separate (v : V) (u : U) : (target v u - assembled v u).rank ≤ deleted := by
    unfold target assembled
    rw [← Finset.sum_sub_distrib]
    apply le_trans _ (total v u)
    generalize (Finset.univ : Finset B) = s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert b s hb ih =>
      rw [Finset.sum_insert hb, Finset.sum_insert hb]
      refine (Q484.Tensor.rankSumBound _ _).trans (Nat.add_le_add ?_ ih)
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      exact (Matrix.rank_mul_le_left _ _).trans
        ((Matrix.rank_mul_le_right _ _).trans (localRank v u b))
  refine ⟨separate, Q484.Katz.actualCorrection22 idx rows hR hn hg left lift hl hd hs ?_⟩
  intro v u
  have eq : lift v u = target v u - assembled v u + (1-left) * assembled v u +
      (left * assembled v u) * (1-corr) := by
    unfold lift
    noncomm_ring
  rw [eq]
  exact (Q484.Tensor.rankSumBound _ _).trans (Nat.add_le_add
    ((Q484.Tensor.rankSumBound _ _).trans (Nat.add_le_add (separate v u)
      (Matrix.rank_mul_le_left _ _))) (Matrix.rank_mul_le_right _ _))

#print axioms pairRightSeparateN7
end Q484.JointCrystal
