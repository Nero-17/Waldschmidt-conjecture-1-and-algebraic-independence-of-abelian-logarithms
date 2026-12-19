import Q484.HeightFull.N7MovingFee29
import Q484.HeightFull.MarkedDeletion

namespace Q484.HeightFull
open Q484.HeightGrid Q484.Height Q484.Crystal Finset
open scoped Classical

theorem n7MovingKeep30 {I J U B : Type} [Fintype I] [AddCommGroup B]
    {K : I → Type} [∀ i, Fintype (K i)] {d N : ℕ} [NeZero N]
    (e : Fin d ≃ SingleCol I J) (β : killedBy N B ≃+ ZMod N × ZMod N)
    (Q : I → B) (mark : ∀ i, K i → B) (R : ℝ)
    (keep : Multiplicative (Fin d → ZMod N) → Prop) :
    let total := Fintype.card (Multiplicative (Fin d → ZMod N))
    let cost := Fintype.card I + 2 + 2 * ∑ i, Fintype.card (K i)
    let point := fun (z : Fin d → ZMod N) (i : I) =>
      (z (e.symm (.inl ()))).val • Q i +
        (β.symm (-(rank61SingleSamplePair e (.inl i) z))).val
    let nonzero := fun z : Fin d → ZMod N =>
      ∀ j : Fin 2, rank61SingleSamplePair e (.inr j) z ≠ 0
    let ok := fun z => MarkedProjection.Good (point z) mark ∧ nonzero z
    let lost := univ.filter fun y : Multiplicative (Fin d → ZMod N) =>
      ok y.toAdd ∧ ¬ keep y
    cost * ⌊R⌋₊^40 ≤ N^2 →
    lost.card * ⌊R⌋₊^40 ≤ total - cost * ⌊R⌋₊^40 * (total / N^2) →
    ∃ except : U → Finset (Multiplicative (Fin d → ZMod N)),
      (∀ u, (except u).card * ⌊R⌋₊^40 ≤ total) ∧
      (∀ u y, y ∉ except u → ok y.toAdd ∧ keep y) ∧
      (∀ z, ok z → nonzero z) := by
  classical
  intro total cost point nonzero ok lost budget extra
  obtain ⟨except, num, avoid⟩ :=
    n7MovingFeeActual29 e β Q mark R (fun _ : U => lost) budget (fun _ => extra)
  refine ⟨except, num, ?_, fun _ hz => hz.2⟩
  intro u y hy
  obtain ⟨outside, hm, hn⟩ := avoid u y hy
  have valid : ok y.toAdd := ⟨hm, hn⟩
  refine ⟨valid, ?_⟩
  by_contra hk
  exact outside (mem_filter.mpr ⟨mem_univ _, valid, hk⟩)

#print axioms n7MovingKeep30
end Q484.HeightFull
