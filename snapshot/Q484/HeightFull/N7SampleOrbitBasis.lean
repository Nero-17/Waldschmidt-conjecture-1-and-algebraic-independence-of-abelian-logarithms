import Q484.HeightFull.N7SampleOrbitActual
import Q484.HeightFull.Rank61DeleteSingle

namespace Q484.HeightFull
open Q484.HeightGrid Q484.Height Q484.Crystal Finset
open scoped Classical

theorem n7SampleOrbitBasis {I J B V : Type} [Fintype I] [AddCommGroup B]
    {K : I → Type} [∀ i, Fintype (K i)] {d N m c : ℕ} [NeZero N]
    (e : Fin d ≃ SingleCol I J) (t : Fin (N^2) ↪ ZMod N × ZMod N)
    (S : Finset (Fin d → ZMod N)) (sub : S ⊆ univ.map (rank61SingleSample e t))
    (size : S.card = m^2)
    (β : killedBy N B ≃+ ZMod N × ZMod N) (Q : I → B)
    (mark : ∀ i, K i → B) (bad : V → Finset (Fin d → ZMod N))
    (fees : ∀ v x, (S.filter fun y => x + y ∈ bad v).card ≤ c) :
    ∀ (x : Fin d → ZMod N) (v : V),
    let a := (x (e.symm (.inl ()))).val
    let rows := S.filter fun y =>
      (MarkedProjection.Good
        (fun i => a • Q i + (β.symm (-(rank61SingleSamplePair e (.inl i) (x+y)))).val)
        mark ∧ ∀ j, (β.symm (rank61SingleSamplePair e (.inr j) (x+y))).val ≠ 0) ∧
      x + y ∉ bad v
    m^2 ≤ rows.card + (Fintype.card I + 2 + 2 * ∑ i, Fintype.card (K i) + c) ∧
      (Fintype.card I + 2 + 2 * ∑ i, Fintype.card (K i) + c < m^2 →
        0 < (rows.card : ℝ)) := by
  intro x v a rows
  let read : I ⊕ Fin 2 → (ZMod N × ZMod N) ↪ B := Sum.elim
    (fun i => ⟨fun z => a • Q i + (β.symm (-z)).val, by
      intro z w h
      exact neg_injective (β.symm.injective (Subtype.ext (add_left_cancel h)))⟩)
    (fun _ => ⟨fun z => (β.symm z).val, by
      intro z w h
      exact β.symm.injective (Subtype.ext h)⟩)
  exact n7SampleOrbitActual e t S sub size read mark bad fees x v

#print axioms n7SampleOrbitBasis
end Q484.HeightFull
