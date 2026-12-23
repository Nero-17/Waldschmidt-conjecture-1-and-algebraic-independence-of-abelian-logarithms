import JV10Translate1720
import Q484Recovery091
open Finset Q484.Geometry Q484.Local Q484.Division Q484.Readout Q484.Criterion
open scoped Classical Fin.CommRing
namespace Q484.Main

theorem recovery095 {n N : ℕ} [NeZero N] {G : Type} [AddCommGroup G]
    (Q : G) (label : (Fin n → ZMod N) →+ G)
    (b : Fin n → ZMod N) (q : ℕ)
    (accept : FullGrid (Fin n) N → Prop) (chart : Option (Fin n) → G → Prop)
    (ha : ∀ x, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
        ¬ accept (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N))
    (x : FullGrid (Fin n) N) :
    let projected := fun y => ∀ j, chart j (gridBlock Q label y j)
    let both := fun y => accept y ∧ projected (discShear b y)
    (∀ a j, gridBlock Q label (discShear b (x + gridTorsionEmbed (Fin n) N a)) j =
      gridBlock Q label (discShear b x) j + label (a j)) ∧
    (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
      ¬ both (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
    Fintype.card (Option (Fin n) → Fin n → ZMod N) +
      (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
        ¬ ∀ j, chart j (gridBlock Q label (discShear b x) j + label (a j))).card * q := by
  intro projected both
  have tr (a : Option (Fin n) → Fin n → ZMod N) (j : Option (Fin n)) :
      gridBlock Q label (discShear b (x + gridTorsionEmbed (Fin n) N a)) j =
        gridBlock Q label (discShear b x) j + label (a j) := by
    rw [shearTranslate1720, gridBlock_translate]
  refine ⟨tr, ?_⟩
  let missed := univ.filter fun a => ¬ accept (x + gridTorsionEmbed (Fin n) N a)
  let bad := univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
    ¬ ∀ j, chart j (gridBlock Q label (discShear b x) j + label (a j))
  have sub : (univ.filter fun a => ¬ both (x + gridTorsionEmbed (Fin n) N a)) ⊆
      missed ∪ bad := by
    intro a hx
    by_cases hacc : accept (x + gridTorsionEmbed (Fin n) N a)
    · refine mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,?_⟩))
      intro hchart
      apply (mem_filter.mp hx).2
      refine ⟨hacc,?_⟩
      intro j
      rw [tr a j]
      exact hchart j
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,hacc⟩))
  have hc := Nat.mul_le_mul_right q ((card_le_card sub).trans (card_union_le _ _))
  rw [Nat.add_mul] at hc
  exact hc.trans (Nat.add_le_add_right (ha x) _)
#print axioms recovery095
end Q484.Main
