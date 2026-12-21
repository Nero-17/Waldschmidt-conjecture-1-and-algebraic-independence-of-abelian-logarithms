import Q484.Stopping.Rectangular
import Q484.MovingCompare.RightSplit

namespace Q484.Mixed
open Q484.Stopping Q484.MovingCompare Q484.Tensor
variable {X I A K : Type} [Field K] [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I]

theorem gridInverse_unique {basis : Matrix X I K} {inv : Matrix I X K}
    (card : Fintype.card X = Fintype.card I) (hi : inv * basis = 1) :
    basis * inv = 1 ∧ ∀ j : Matrix I X K, j * basis = 1 → j = inv := by
  have h := rectangular_rightInverse (Fintype.equivOfCardEq card) basis inv hi
  refine ⟨h, fun j hj => ?_⟩
  calc
    j = j * (basis * inv) := by rw [h, Matrix.mul_one]
    _ = inv := by rw [← Matrix.mul_assoc, hj, Matrix.one_mul]

theorem gridInverse_common [Nonempty A] {basis : Matrix X I K}
    (card : Fintype.card X = Fintype.card I) (P : A → Matrix I X K → Prop)
    (letters : ∀ a, ∃ j : Matrix I X K, j * basis = 1 ∧ P a j) :
    ∃ inv : Matrix I X K, inv * basis = 1 ∧ basis * inv = 1 ∧ ∀ a, P a inv := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨inv,hi,_⟩ := letters a
  obtain ⟨hr,hu⟩ := gridInverse_unique card hi
  refine ⟨inv,hi,hr,fun b => ?_⟩
  obtain ⟨j,hj,hp⟩ := letters b
  rwa [← hu j hj]

theorem gridCorrection_split (τ : K →+* ℂ) (left corr lift : Matrix X X K)
    (err : Matrix X X ℂ) :
    (left * corr + lift).map τ = (left.map τ - err) +
      ((-left) * (1 - corr) + lift).map τ + err ∧
    (((-left) * (1 - corr) + lift).map τ).rank ≤ (1 - corr).rank + lift.rank := by
  constructor
  · rw [Matrix.mul_sub, Matrix.mul_one, neg_mul]
    ext i j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
      map_add, map_sub, map_neg]
    abel
  · exact (mapped_rank_le _ τ).trans ((rankSumBound _ _).trans
      (Nat.add_le_add (Matrix.rank_mul_le_right _ _) le_rfl))

theorem gridLetter_split (τ : K →+* ℂ) (Z left corr lift : A → Matrix X X K)
    (err : A → Matrix X X ℂ) (hz : ∀ a, Z a = left a * corr a + lift a) :
    ∃ E : A → Matrix X X ℂ, ∀ a,
      (Z a).map τ = ((left a).map τ - err a) + E a + err a ∧
      (E a).rank ≤ (1 - corr a).rank + (lift a).rank := by
  refine ⟨fun a => ((-left a) * (1 - corr a) + lift a).map τ, fun a => ?_⟩
  rw [hz a]
  exact gridCorrection_split τ _ _ _ _

end Q484.Mixed
