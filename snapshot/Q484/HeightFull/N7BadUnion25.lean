import Q484.HeightFull.N7BadFiber24

namespace Q484.HeightFull
open Q484.HeightGrid Q484.Height Finset
open scoped Classical

theorem n7BadUnion25 {I J U : Type} [Fintype I] {d N : ℕ} [NeZero N] {R : ℝ}
    (e : Fin d ≃ SingleCol I J)
    (good nonzero : (Fin d → ZMod N) → Prop)
    (keep : Multiplicative (Fin d → ZMod N) → Prop)
    (poles : U → I ⊕ Fin 2 → Finset (ZMod N × ZMod N))
    (budget : ∀ u, (∑ i, (poles u i).card) * ⌊R⌋₊^40 ≤ N^2)
    (cover : ∀ u (y : Multiplicative (Fin d → ZMod N)),
      ¬ ((good y.toAdd ∧ nonzero y.toAdd) ∧ keep y) →
      ∃ i, rank61SingleSamplePair e i y.toAdd ∈ poles u i) :
    let ok := fun z => good z ∧ nonzero z
    let except := fun u => univ.biUnion fun i => (poles u i).biUnion fun z =>
      (univ : Finset (Multiplicative (Fin d → ZMod N))).filter fun y =>
        rank61SingleSamplePair e i y.toAdd = z
    (∀ u, (except u).card * ⌊R⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod N))) ∧
    (∀ u y, y ∉ except u → ok y.toAdd ∧ keep y) ∧
    (∀ z, ok z → nonzero z) := by
  classical
  intro ok except
  let fiber := fun i z => (univ : Finset (Multiplicative (Fin d → ZMod N))).filter
    fun y => rank61SingleSamplePair e i y.toAdd = z
  let bad := fun u i => (poles u i).biUnion (fiber i)
  let q := Fintype.card (Multiplicative (Fin d → ZMod N)) / N^2
  let fee := fun u i => (poles u i).card * q
  have bound : ∀ u i, (bad u i).card ≤ fee u i := by
    intro u i
    calc
      (bad u i).card ≤ ∑ z ∈ poles u i, (fiber i z).card := card_biUnion_le
      _ ≤ ∑ _z ∈ poles u i, q := sum_le_sum fun z _ =>
        n7BadFiber24 e i z (fiber i z) (fun _ hy => (mem_filter.mp hy).2)
      _ = fee u i := by simp [fee]
  have total : ∀ u, (∑ i, fee u i) * ⌊R⌋₊^40 ≤
      Fintype.card (Multiplicative (Fin d → ZMod N)) := by
    intro u
    unfold fee
    rw [← Finset.sum_mul, mul_right_comm]
    exact (Nat.mul_le_mul_right q (budget u)).trans (by
      rw [mul_comm (N^2) q]
      exact Nat.div_mul_le_self _ _)
  refine n7RowFees23 good nonzero keep bad fee bound total ?_
  intro u y hy
  obtain ⟨i, hi⟩ := cover u y hy
  exact ⟨i, mem_biUnion.mpr ⟨_, hi, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩⟩

#print axioms n7BadUnion25
end Q484.HeightFull
