import Q484.HeightFull.Rank61DeleteSingle
import Q484.HeightFull.ChosenGeneratorDeleteAll

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Scales Filter
open scoped Classical
variable {I : Type} [LinearOrder I] [Fintype I] {d : ℕ}

/-- A single chart per permutation, fixed before changing the torsion basis.
The other half of the deletion budget is available for the receiving chart. -/
theorem singleChartBudget (e : Fin d ≃ SingleCol I (PairIndex I)) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ [NeZero (m^k)],
      ∀ {B : Type} [AddCommGroup B] (β : killedBy (m^k) B ≃+ ZMod (m^k) × ZMod (m^k))
      (π : Equiv.Perm (Multiplicative (Fin d → ZMod (m^k)))),
    ∃ chart : Finset (Multiplicative (Fin d → ZMod (m^k))),
      chart.card * (m^k)^2 ≤ (Fintype.card I + 2) * Fintype.card (Multiplicative (Fin d → ZMod (m^k))) ∧
      chart.card * (2 * ⌊smoothR m⌋₊^40) ≤ Fintype.card (Multiplicative (Fin d → ZMod (m^k))) ∧
      ∀ {A : Type} [AddCommGroup A] (β' : killedBy (m^k) A ≃+ ZMod (m^k) × ZMod (m^k)),
      ∀ x ∉ chart, ∀ i : I ⊕ (Fin 2 ⊕ Fin 2),
        chosenGeneratorBase β' (((π x).toAdd ∘ e.symm) ∘ collapseCol) i ≠ 0 := by
  filter_upwards [chosenDeleteBudget (2 * Fintype.card I)] with m hm
  intro k hk nz B _ β π
  obtain ⟨chart,ht,hx⟩ := rank61DeleteSingle e β π
  refine ⟨chart,ht,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < Fintype.card I + 2 by omega)
    rw [← mul_assoc,mul_comm (Fintype.card I + 2),mul_assoc,← mul_assoc (Fintype.card I + 2)]
    rw [show (Fintype.card I + 2) * 2 = 2 * Fintype.card I + 4 by omega]
    exact (Nat.mul_le_mul_left _ (hm k hk)).trans ht
  · intro A _ β' x h i
    have transfer (v : ZMod (m^k) × ZMod (m^k)) (hv : (β'.symm v).val = 0) :
        (β.symm v).val = 0 := by
      have zero : v = 0 := by
        apply β'.symm.injective
        rw [map_zero]
        exact Subtype.ext hv
      rw [zero,map_zero]
      rfl
    intro hz
    apply hx x h i
    rcases i with i|i|i <;> exact transfer _ hz

#print axioms singleChartBudget
end Q484.HeightGrid
