import Q484.SingleCrystal.PairMaskTranslateN6
namespace Q484.HeightGrid
open scoped Classical

theorem pairMaskSumN6 {G V W B Label : Type} [AddGroup G] [Fintype G]
    [DecidableEq G] [Fintype B] [Fintype W]
    (label : G → Label) (j₀ : B → Label)
    (rows : B → Finset G) (miss : Finset G)
    (fixed : ∀ b x, x ∈ rows b → label x = j₀ b)
    (partition : ∀ i b, i ≠ b → j₀ i = j₀ b → Disjoint (rows i) (rows b))
    (covers : ∀ x, x ∈ miss ∨ ∃ b, x ∈ rows b)
    (accept : V × W → G → Prop) (offset : V × W → G)
    (perm : V × W → Equiv.Perm G) (act : ∀ a y, perm a y = y + offset a)
    (count : ℕ) {R : ℝ} (hR : 0 < R)
    (hm : 2 * (miss.card:ℝ) * R^31 ≤ Fintype.card G)
    (hlength : ∀ b, 2 * ((Fintype.card W:ℝ) * (count:ℝ)) * R^31 ≤ (rows b).card)
    (sparse : ∀ v b w, ∃ exceptions : Finset G, exceptions.card ≤ count ∧
      ∀ x ∈ rows b, ¬ accept (v,w) (perm (v,w) x) → x ∈ exceptions) :
    (∀ a z, pairSaturatedN6 accept offset a z → accept a z) ∧
    (∀ v w u z, ¬ pairSaturatedN6 accept offset (v,w) z →
      ¬ pairSaturatedN6 accept offset (v,u) (z - offset (v,w) + offset (v,u))) ∧
    ∀ v w, ((Finset.univ.filter fun y =>
      ¬ pairSaturatedN6 accept offset (v,w) (perm (v,w) y)).card:ℝ) * R^31 ≤ Fintype.card G := by
  classical
  refine pairMaskTranslateN6 label j₀ rows miss fixed partition covers accept offset perm act
    (Fintype.card W * count) hR hm (by simpa only [Nat.cast_mul] using hlength) ?_
  intro v b
  choose exc bound hits using sparse v b
  refine ⟨Finset.univ.biUnion exc, ?_, ?_⟩
  · calc
      _ ≤ ∑ w, (exc w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w : W, count := Finset.sum_le_sum fun w _ => bound w
      _ = _ := by simp
  · intro x hx w hw
    exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, hits w x hx hw⟩

#print axioms pairMaskSumN6
end Q484.HeightGrid
