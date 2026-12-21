import JV10Mask1720
open Finset Q484.Geometry Q484.Local Q484.Division Q484.Readout Q484.Criterion
open scoped Classical Fin.CommRing
namespace Q484.Main

variable {n N : ℕ} [NeZero N]
theorem shearTranslate1720 (b : Fin n → ZMod N)
    (x : FullGrid (Fin n) N) (a : Option (Fin n) → Fin n → ZMod N) :
    discShear b (x + gridTorsionEmbed (Fin n) N a) =
      discShear b x + gridTorsionEmbed (Fin n) N a := by
  change (x.1 + 0, x.2.1 + a none + (x.1 + 0).val • b,
    x.2.2 + (fun j => a (some j))) =
    (x.1 + 0, x.2.1 + x.1.val • b + a none, x.2.2 + (fun j => a (some j)))
  rw [add_zero, add_right_comm (x.2.1) (a none)]

theorem translatedShearBudget1720 (b : Fin n → ZMod N) (q : ℕ)
    (accept chart both : FullGrid (Fin n) N → Prop)
    (ha : ∀ x, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
        ¬ accept (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N))
    (h : ∀ x, accept x → chart (discShear b x) → both x)
    (x : FullGrid (Fin n) N) :
    (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
      ¬ both (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
    Fintype.card (Option (Fin n) → Fin n → ZMod N) +
      (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
        ¬ chart (discShear b x + gridTorsionEmbed (Fin n) N a)).card * q := by
  classical
  let missed := univ.filter fun a => ¬ accept (x + gridTorsionEmbed (Fin n) N a)
  let bad := univ.filter fun a => ¬ chart (discShear b x + gridTorsionEmbed (Fin n) N a)
  have sub : (univ.filter fun a => ¬ both (x + gridTorsionEmbed (Fin n) N a)) ⊆
      missed ∪ bad := by
    intro a hbad
    by_cases hacc : accept (x + gridTorsionEmbed (Fin n) N a)
    · refine mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,?_⟩))
      intro hchart
      exact (mem_filter.mp hbad).2 (h _ hacc (by rw [shearTranslate1720]; exact hchart))
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,hacc⟩))
  have hc := Nat.mul_le_mul_right q ((card_le_card sub).trans (card_union_le _ _))
  rw [Nat.add_mul] at hc
  exact hc.trans (Nat.add_le_add_right (ha x) _)
end Q484.Main

