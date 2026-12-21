import Q484.HeightFull.N7OrbitSubfamily
import Q484.HeightFull.Rank61SingleSample

namespace Q484.HeightFull
open Q484.HeightGrid Q484.Height Finset
open scoped Classical

theorem n7SampleOrbitActual {I J B V : Type} [Fintype I] [AddCommGroup B]
    {K : I → Type} [∀ i, Fintype (K i)] {d N m c : ℕ} [NeZero N]
    (e : Fin d ≃ SingleCol I J) (t : Fin (N^2) ↪ ZMod N × ZMod N)
    (S : Finset (Fin d → ZMod N)) (sub : S ⊆ univ.map (rank61SingleSample e t))
    (size : S.card = m^2)
    (read : I ⊕ Fin 2 → (ZMod N × ZMod N) ↪ B)
    (mark : ∀ i, K i → B) (bad : V → Finset (Fin d → ZMod N))
    (fees : ∀ v x, (S.filter fun y => x + y ∈ bad v).card ≤ c) :
    ∀ (x : Fin d → ZMod N) (v : V),
    let proj := fun i y => read i (rank61SingleSamplePair e i (x + y))
    let rows := S.filter fun y =>
      (MarkedProjection.Good (fun i => proj (.inl i) y) mark ∧
        ∀ j, proj (.inr j) y ≠ 0) ∧ x + y ∉ bad v
    m^2 ≤ rows.card + (Fintype.card I + 2 + 2 * ∑ i, Fintype.card (K i) + c) ∧
      (Fintype.card I + 2 + 2 * ∑ i, Fintype.card (K i) + c < m^2 →
        0 < (rows.card : ℝ)) := by
  classical
  intro x v proj rows
  have inj : ∀ i, Set.InjOn (proj i) (↑S : Set (Fin d → ZMod N)) := by
    intro i y hy z hz h
    obtain ⟨a, _, rfl⟩ := mem_map.mp (sub hy)
    obtain ⟨b, _, rfl⟩ := mem_map.mp (sub hz)
    have eq := (read i).injective h
    rw [rank61SingleSample_pair, rank61SingleSample_pair] at eq
    exact congrArg (rank61SingleSample e t) (t.injective (add_left_cancel eq))
  let mask := fun w => S.filter fun y => x + y ∈ bad w
  letI : DecidableEq (Fin d → ZMod N) := fun a b => Classical.propDecidable (a = b)
  have h := n7OrbitSubfamily S proj inj mark mask (fun _ => c) (by
    intro w
    have submask : S ∩ mask w ⊆ mask w := fun _ hw => (mem_inter.mp hw).2
    exact (card_le_card submask).trans (fees w x)) v
  have eq : (S.filter fun y =>
      (MarkedProjection.Good (fun i => proj (.inl i) y) mark ∧
        ∀ j, proj (.inr j) y ≠ 0) ∧ y ∉ mask v) = rows := by
    ext y
    by_cases hy : y ∈ S <;> simp [rows, mask, hy]
  dsimp only at h
  rw [eq, size] at h
  exact h

#print axioms n7SampleOrbitActual
end Q484.HeightFull
