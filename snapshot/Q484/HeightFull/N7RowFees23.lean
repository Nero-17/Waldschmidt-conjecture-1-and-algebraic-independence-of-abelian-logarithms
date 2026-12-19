import Q484.HeightFull.N7CorrectedFinite

namespace Q484.HeightFull
open Finset
open scoped Classical

theorem n7RowFees23 {d N : ℕ} [NeZero N] {U₀ I : Type} [Fintype I] {R : ℝ}
    (good nonzero : (Fin d → ZMod N) → Prop)
    (keep : Multiplicative (Fin d → ZMod N) → Prop)
    (bad : U₀ → I → Finset (Multiplicative (Fin d → ZMod N)))
    (fee : U₀ → I → ℕ)
    (bound : ∀ u i, (bad u i).card ≤ fee u i)
    (budget : ∀ u, (∑ i, fee u i) * ⌊R⌋₊^40 ≤
      Fintype.card (Multiplicative (Fin d → ZMod N)))
    (cover : ∀ u (y : Multiplicative (Fin d → ZMod N)), ¬ ((good y.toAdd ∧ nonzero y.toAdd) ∧ keep y) →
      ∃ i, y ∈ bad u i) :
    let ok := fun z => good z ∧ nonzero z
    let except := fun u => univ.biUnion (bad u)
    (∀ u, (except u).card * ⌊R⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod N))) ∧
    (∀ u y, y ∉ except u → ok y.toAdd ∧ keep y) ∧
    (∀ z, ok z → nonzero z) := by
  classical
  intro ok except
  refine ⟨?_, ?_, fun _ hz => hz.2⟩
  · intro u
    have total : (except u).card ≤ ∑ i, fee u i := by
      unfold except
      calc
        _ ≤ ∑ i, (bad u i).card := by apply Finset.card_biUnion_le
        _ ≤ _ := sum_le_sum fun i _ => bound u i
    exact (Nat.mul_le_mul_right _ total).trans (budget u)
  · intro u y hy
    by_contra h
    obtain ⟨i, hi⟩ := cover u y h
    exact hy (mem_biUnion.mpr ⟨i, mem_univ i, hi⟩)

#print axioms n7RowFees23
end Q484.HeightFull
