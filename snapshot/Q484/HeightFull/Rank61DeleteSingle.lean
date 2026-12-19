import Q484.HeightFull.Rank61DeletePaper
import Q484.HeightFull.SameCurveAugment

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal
open scoped Classical
variable {I B : Type} [LinearOrder I] [Fintype I] [AddCommGroup B]
    {d N : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem rank61DeleteSingle (e : Fin d ≃ SingleCol I (PairIndex I))
    (β : killedBy N B ≃+ ZMod N × ZMod N) (π : Equiv.Perm G) :
    ∃ chart : Finset G, chart.card * N^2 ≤ (Fintype.card I + 2) * Fintype.card G ∧
      ∀ x ∉ chart, ∀ i : I ⊕ (Fin 2 ⊕ Fin 2),
        chosenGeneratorBase β (((π x).toAdd ∘ e.symm) ∘ collapseCol) i ≠ 0 := by
  let axis : I ⊕ Fin 2 → Fin 2 → Fin d := Sum.elim
    (fun i a => e.symm (.inr (.inl (.inl (i,a)))))
    (fun j a => e.symm (.inr (.inr (a,j))))
  have pair (i) : axis i 0 ≠ axis i 1 := by
    cases i <;> apply e.symm.injective.ne <;> simp
  obtain ⟨chart,hc,nonzero⟩ := rank61DeletePaper π axis pair
  refine ⟨chart,hc,?_⟩
  intro x hx i hz
  have hu (v : ZMod N × ZMod N) (hv : (β.symm v).val = 0) : v = 0 := by
    apply β.symm.injective
    rw [map_zero]
    exact Subtype.ext hv
  rcases i with i|i|i
  · apply nonzero x hx (.inl i)
    apply neg_eq_zero.mp
    exact hu _ hz
  · exact nonzero x hx (.inr i) (hu _ hz)
  · exact nonzero x hx (.inr i) (hu _ hz)

#print axioms rank61DeleteSingle
end Q484.HeightGrid