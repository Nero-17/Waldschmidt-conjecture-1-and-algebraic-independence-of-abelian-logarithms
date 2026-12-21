import JZTowerProjection
import JZTowerDeleted

namespace Q484.HeightGrid
open scoped Classical

theorem towerOrbitDeletedRows {B D S W : Type} [Fintype B]
    {G : B → Type} [∀ b, AddCommGroup (G b)]
    {K : W → Type} [∀ w, NormedField (K w)]
    (N : ℕ) (r : ℝ) (base P : ∀ b, G b)
    (order : ∀ b, addOrderOf (P b) = N)
    (deleted : B → Finset D) (center : ∀ b, D → G b)
    (H : W → ∀ b, AddSubgroup (G b)) (coord : ∀ w b, G b → K w)
    (zero : ∀ w b, ∀ z ∈ H w b, coord w b z = 0 → z = 0)
    (ball : ∀ w b, ∀ z ∈ H w b, ‖coord w b z‖ < ‖(N : K w)‖)
    (expansion : ∀ w b, ∀ z ∈ H w b, N • z = 0 →
      ‖(N : K w) * coord w b z‖ ≤ ‖coord w b z‖ ^ 2)
    (support : Fin (N / ⌈r ^ 60⌉₊) → Finset W)
    (regular : ∀ g : Fin (N / ⌈r ^ 60⌉₊), W → S → B → D →
      Fin (towerBlockLength N ⌈r ^ 60⌉₊ g) → Prop)
    (good : ∀ g, ∀ w ∈ support g, ∀ b, ∀ x ∈ deleted b,
      ∀ i : Fin (towerBlockLength N ⌈r ^ 60⌉₊ g),
        base b + (towerBlockIndex N ⌈r ^ 60⌉₊ ⟨g,i⟩).val • P b - center b x ∉ H w b →
          ∀ u, regular g w u b x i) :
    ∃ bad : ∀ g : Fin (N / ⌈r ^ 60⌉₊), W → Finset (Fin (towerBlockLength N ⌈r ^ 60⌉₊ g)),
      (∀ g w, (bad g w).card ≤ ∑ b, (deleted b).card) ∧
      (∀ g w, w ∉ support g → bad g w = ∅) ∧
      ∀ g, ∀ w ∈ support g, ∀ i ∉ bad g w, ∀ u b, ∀ x ∈ deleted b,
        regular g w u b x i := by
  let rows := fun (g : Fin (N / ⌈r ^ 60⌉₊)) (w : W) (b : B) (x : D) =>
    Finset.univ.filter (fun i : Fin (towerBlockLength N ⌈r ^ 60⌉₊ g) =>
      base b + (towerBlockIndex N ⌈r ^ 60⌉₊ ⟨g,i⟩).val • P b - center b x ∈ H w b)
  refine ⟨fun g w => if w ∈ support g then
    Finset.univ.biUnion (fun b => (deleted b).biUnion (rows g w b)) else ∅, ?_, ?_, ?_⟩
  · intro g w
    by_cases hw : w ∈ support g
    · simp only [if_pos hw]
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_)
      intro b _
      refine Finset.card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _x ∈ deleted b, 1 := by
          refine Finset.sum_le_sum ?_
          intro x _
          exact towerProjectionMergedRows (base b) (order b) r g (H w b) (coord w b)
            (zero w b) (ball w b) (expansion w b) (center b x)
        _ = _ := by simp
    · simp [hw]
  · intro g w hw
    exact if_neg hw
  · intro g w hw i hi u b x hx
    simp only [if_pos hw] at hi
    refine good g w hw b x hx i ?_ u
    intro h
    exact hi (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩⟩)

#print axioms towerOrbitDeletedRows
end Q484.HeightGrid
