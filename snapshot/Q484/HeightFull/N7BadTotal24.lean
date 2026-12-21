import Q484.HeightFull.N7RowFees23

namespace Q484.HeightFull
open Finset
open scoped Classical

theorem n7BadTotal24 {d N : ℕ} [NeZero N] {U₀ I T : Type} [Fintype I] [Fintype T]
    {R : ℝ}
    (good nonzero : (Fin d → ZMod N) → Prop)
    (keep : Multiplicative (Fin d → ZMod N) → Prop)
    (split : I → Multiplicative (Fin d → ZMod N) ≃ (ZMod N × ZMod N) × T)
    (dim : Fintype.card (Multiplicative (Fin d → ZMod N)) = N^2 * Fintype.card T)
    (poles : U₀ → I → Finset (ZMod N × ZMod N))
    (budget : ∀ u, (∑ i, (poles u i).card) * ⌊R⌋₊^40 ≤ N^2)
    (cover : ∀ u (y : Multiplicative (Fin d → ZMod N)),
      ¬ ((good y.toAdd ∧ nonzero y.toAdd) ∧ keep y) →
      ∃ i, (split i y).1 ∈ poles u i) :
    let ok := fun z => good z ∧ nonzero z
    ∃ except : U₀ → Finset (Multiplicative (Fin d → ZMod N)),
      (∀ u, (except u).card * ⌊R⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod N))) ∧
      (∀ u y, y ∉ except u → ok y.toAdd ∧ keep y) ∧
      (∀ z, ok z → nonzero z) := by
  classical
  intro ok
  let bad := fun u i => ((poles u i).product (univ : Finset T)).map (split i).symm.toEmbedding
  let fee := fun u i => (poles u i).card * Fintype.card T
  have bound : ∀ u i, (bad u i).card ≤ fee u i := by
    intro u i
    simp [bad, fee, card_product]
  have total : ∀ u, (∑ i, fee u i) * ⌊R⌋₊^40 ≤
      Fintype.card (Multiplicative (Fin d → ZMod N)) := by
    intro u
    unfold fee
    rw [← Finset.sum_mul, mul_right_comm, dim]
    exact Nat.mul_le_mul_right _ (budget u)
  refine ⟨fun u => univ.biUnion (bad u), n7RowFees23 good nonzero keep bad fee bound total ?_⟩
  intro u y hy
  obtain ⟨i, hi⟩ := cover u y hy
  exact ⟨i, mem_map.mpr ⟨split i y, mem_product.mpr ⟨hi, mem_univ _⟩,
    (split i).symm_apply_apply y⟩⟩

#print axioms n7BadTotal24
end Q484.HeightFull
