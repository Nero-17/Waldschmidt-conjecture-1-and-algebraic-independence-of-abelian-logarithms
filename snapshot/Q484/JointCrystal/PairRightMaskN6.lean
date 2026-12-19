import Q484.JointCrystal.PairRightFixN6
import Q484.SingleCrystal.PairGuardMaskN6
import Q484.MovingCompare.RowSplit

namespace Q484.JointCrystal
open scoped Classical

theorem pairRightMaskN6 {J G K V W B : Type}
    [Fintype J] [DecidableEq J] [AddGroup G] [Fintype G] [DecidableEq G]
    [Field K] [Fintype B] {R : ℝ}
    (rows : B → Finset G) (bad : V → B → Finset G) (miss : Finset G)
    (raw ideal : V → W → Matrix (J × Multiplicative G) (J × Multiplicative G) K)
    (cover : ∀ v w y, (∃ i j, ideal v w (i, Multiplicative.ofAdd y) j ≠
      raw v w (i, Multiplicative.ofAdd y) j) → y ∈ miss ∨ ∃ b, y ∈ bad v b)
    (total : ∑ b, (rows b).card ≤ Fintype.card G)
    (hR : 0 < R)
    (hm : 2 * (miss.card:ℝ) * R^31 ≤ Fintype.card G)
    (hb : ∀ v b, 2 * ((bad v b).card:ℝ) * R^31 ≤ (rows b).card)
    (accept : V × W → G → Prop) (perm : V × W → Equiv.Perm G)
    (matchRows : ∀ v w y, y ∈ miss ∨ (∃ b, y ∈ bad v b) →
      ¬ accept (v,w) (perm (v,w) y)) :
    ∃ deleted : ℕ, (deleted:ℝ)*R^31 ≤ Fintype.card (J × G) ∧
      (∀ v w, (ideal v w - raw v w).rank ≤ deleted) ∧
      ∀ v w, (ideal v w - raw v w).rank ≤ Fintype.card J *
        (Finset.univ.filter fun y => ¬ accept (v,w) (perm (v,w) y)).card := by
  obtain ⟨mask, fits, deleted, hd, hsize⟩ := Q484.HeightGrid.pairGuardMaskN6 J rows bad miss
    (fun v w y => ∃ i j, ideal v w (i, Multiplicative.ofAdd y) j ≠
      raw v w (i, Multiplicative.ofAdd y) j) cover total hR hm hb
  have aux (v : V) (w : W) (s : Finset G)
      (ok : ∀ y, (∃ i j, ideal v w (i, Multiplicative.ofAdd y) j ≠
          raw v w (i, Multiplicative.ofAdd y) j) → y ∈ s) :
      (ideal v w - raw v w).rank ≤ (Finset.univ (α := J) ×ˢ s).card := by
    apply Q484.MovingCompare.rank_rows (I := J × Multiplicative G) (Finset.univ (α := J) ×ˢ s)
    intro i hi j
    rw [Matrix.sub_apply, sub_eq_zero]
    by_contra h
    exact hi (Finset.mem_product.mpr ⟨Finset.mem_univ _, ok i.2.toAdd ⟨i.1,j,h⟩⟩)
  refine ⟨deleted, hsize, fun v w => (aux v w _ (fits v w)).trans (hd v), ?_⟩
  intro v w
  rw [← Finset.card_univ, ← Finset.card_product]
  exact aux v w _ fun y h => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, matchRows v w y (cover v w y h)⟩

#print axioms pairRightMaskN6
end Q484.JointCrystal
