import JPShiftMarked
namespace Q484.Main
open Finset

/-- Manuscript line 920. Each family retains its own coordinate bounds
and risk estimates. No independence between families is required. -/
theorem shift_two_rows {Row Grid F I : Type} [Fintype Row] [Fintype Grid]
    [Fintype F] [Fintype I] [Nonempty Grid] [DecidableEq Row] [DecidableEq Grid]
    {n : ℕ} (v : Row ≃ (Fin (n+1) → Grid)) (i : F → Fin (n+1)) (j : I → Fin (n+1))
    (L c d M N : ℕ) (B : F → Finset Grid) (C : I → Finset Grid)
    (hb : ∀ t, (B t).card ≤ M) (hc : ∀ t, (C t).card ≤ N)
    (hf : (Fintype.card F : ℝ) * (L : ℝ)^c * ((M : ℝ) / Fintype.card Grid)^c < 1 / 3)
    (hi : (Fintype.card I : ℝ) * (L : ℝ)^d * ((N : ℝ) / Fintype.card Grid)^d < 1 / 3) :
    let f := fun t : F => univ.filter (fun x : Fin L → Row =>
      c ≤ (univ.filter (fun k => v (x k) (i t) ∈ B t)).card)
    let g := fun t : I => univ.filter (fun x : Fin L → Row =>
      d ≤ (univ.filter (fun k => v (x k) (j t) ∈ C t)).card)
    let bad := univ.biUnion f ∪ univ.biUnion g
    bad.card * 3 < 2 * Fintype.card (Fin L → Row) ∧
      Fintype.card (Fin L → Row) < (univ \ bad).card * 3 := by
  intro f g bad
  have h₁ : (univ.biUnion f).card * 3 < Fintype.card (Fin L → Row) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right 3 Finset.card_biUnion_le)
      (shift_marked_rows v i L c M B hb hf)
  have h₂ : (univ.biUnion g).card * 3 < Fintype.card (Fin L → Row) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right 3 Finset.card_biUnion_le)
      (shift_marked_rows v j L d N C hc hi)
  have hu : bad.card ≤ (univ.biUnion f).card + (univ.biUnion g).card :=
    Finset.card_union_le _ _
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ bad), Finset.card_univ]
  omega

end Q484.Main
#print axioms Q484.Main.shift_two_rows