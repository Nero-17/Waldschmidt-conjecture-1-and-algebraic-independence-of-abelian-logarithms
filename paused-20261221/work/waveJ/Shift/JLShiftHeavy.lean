import Mathlib

namespace Q484.Main
open Finset

/-- For one row test, count every ordered draw with at least c failures
by one of its c-element sets of failing positions. -/
theorem shift_heavy_card {Ω : Type} [DecidableEq Ω] {L : ℕ}
    (draws : Finset Ω) (fail : Ω → Finset (Fin L))
    (c scale degree : ℕ)
    (fixed : ∀ s : Finset (Fin L), s.card = c →
      (draws.filter (fun x => s ⊆ fail x)).card * scale ≤ degree * draws.card) :
    (draws.filter (fun x => c ≤ (fail x).card)).card * scale ≤
      L.choose c * degree * draws.card := by
  let sets := (univ : Finset (Fin L)).powersetCard c
  let event := fun s : Finset (Fin L) => draws.filter (fun x => s ⊆ fail x)
  have cover : draws.filter (fun x => c ≤ (fail x).card) ⊆ sets.biUnion event := by
    intro x hx
    obtain ⟨hdraw,hcard⟩ := mem_filter.mp hx
    have hpos : 0 < ((fail x).powersetCard c).card := by
      rw [Finset.card_powersetCard]
      exact Nat.choose_pos hcard
    obtain ⟨s,hs'⟩ := Finset.card_pos.mp hpos
    obtain ⟨hsub,hs⟩ := Finset.mem_powersetCard.mp hs'
    exact mem_biUnion.mpr ⟨s,mem_powersetCard.mpr ⟨subset_univ _,hs⟩,
      mem_filter.mpr ⟨hdraw,hsub⟩⟩
  calc
    _ ≤ (∑ s ∈ sets, (event s).card) * scale :=
      Nat.mul_le_mul_right scale ((card_le_card cover).trans (by apply Finset.card_biUnion_le))
    _ ≤ ∑ _s ∈ sets, degree * draws.card := by
      rw [Finset.sum_mul]
      exact sum_le_sum fun s hs => fixed s (mem_powersetCard.mp hs).2
    _ = _ := by simp [sets, card_powersetCard, Nat.mul_assoc]

end Q484.Main
#print axioms Q484.Main.shift_heavy_card
