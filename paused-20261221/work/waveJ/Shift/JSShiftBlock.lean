import Mathlib
namespace Q484.Main
open Finset
theorem shift_unify {A B : Type} {L c d : ℕ}
    (F : A → Finset (Fin L)) (I : B → Finset (Fin L))
    (hf : ∀ a, (F a).card < c) (hi : ∀ b, (I b).card < d)
    (a : A) (b : B) (block : Finset (Fin L)) :
    (F a ∪ I b).card < c + d ∧
    (block ∩ (F a ∪ I b)).card < c + d ∧
    block.card - (c + d) ≤ (block \ (F a ∪ I b)).card := by
  have h := lt_of_le_of_lt (Finset.card_union_le (F a) (I b))
    (Nat.add_lt_add (hf a) (hi b))
  have hb : (block ∩ (F a ∪ I b)).card < c + d :=
    lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_right) h
  have he := Finset.card_sdiff_add_card_inter block (F a ∪ I b)
  exact ⟨h, hb, by omega⟩

theorem shift_factor_union {Factor : Type} [Fintype Factor] {L g : ℕ}
    (B : Factor → Finset (Fin L)) (h : ∀ f, (B f).card ≤ g) :
    (univ.biUnion B).card ≤ Fintype.card Factor * g ∧
      ∀ block : Finset (Fin L),
        block.card - Fintype.card Factor * g ≤ (block \ univ.biUnion B).card := by
  have bound : (univ.biUnion B).card ≤ Fintype.card Factor * g := by
    refine card_biUnion_le.trans ?_
    exact (sum_le_sum (fun i _ => h i)).trans_eq (by simp)
  refine ⟨bound, fun block => ?_⟩
  have cover : block ⊆ (block \ univ.biUnion B) ∪ univ.biUnion B := by
    intro x hx
    by_cases hmem : x ∈ univ.biUnion B
    · exact mem_union_right _ hmem
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hmem⟩)
  exact Nat.sub_le_iff_le_add.mpr ((card_le_card cover).trans
    ((card_union_le _ _).trans (Nat.add_le_add le_rfl bound)))
end Q484.Main
#print axioms Q484.Main.shift_unify
#print axioms Q484.Main.shift_factor_union
