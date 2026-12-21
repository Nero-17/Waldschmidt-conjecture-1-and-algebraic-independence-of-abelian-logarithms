import JBTowerMerged
import JZTowerReceive

namespace Q484.HeightGrid
open scoped Classical

theorem towerMergedReceiveRows {B D S W : Type} [Fintype B]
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
    (support receivers : Fin (N / ⌈r ^ 60⌉₊) → Finset W)
    (regular : ∀ g : Fin (N / ⌈r ^ 60⌉₊), W → S → B → D →
      Fin (towerBlockLength N ⌈r ^ 60⌉₊ g) → Prop)
    (good : ∀ g, ∀ w ∈ support g, ∀ b, ∀ x ∈ deleted b,
      ∀ i : Fin (towerBlockLength N ⌈r ^ 60⌉₊ g),
        base b + (towerBlockIndex N ⌈r ^ 60⌉₊ ⟨g,i⟩).val • P b - center b x ∉ H w b →
          ∀ u, regular g w u b x i)
    (outside : ∀ g w, w ∉ support g → ∀ i u b, ∀ x ∈ deleted b, regular g w u b x i)
    (receive : ∀ g, ∀ w ∈ support g, w ∈ receivers g → ∀ b, ∀ x ∈ deleted b,
      ∀ i : Fin (towerBlockLength N ⌈r ^ 60⌉₊ g),
        ∃ T u : G b, T ≠ 0 ∧ N • T = 0 ∧ u ∈ H w b ∧
          base b + (towerBlockIndex N ⌈r ^ 60⌉₊ ⟨g,i⟩).val • P b - center b x = T + u) :
    ∃ bad : ∀ g : Fin (N / ⌈r ^ 60⌉₊), W → Finset (Fin (towerBlockLength N ⌈r ^ 60⌉₊ g)),
      (∀ g w, (bad g w).card ≤ ∑ b, (deleted b).card) ∧
      (∀ g w, w ∉ support g → bad g w = ∅) ∧
      (∀ g w, w ∈ receivers g → bad g w = ∅) ∧
      (∀ g w i, i ∉ bad g w ↔ ∀ u b, ∀ x ∈ deleted b, regular g w u b x i) := by
  refine towerMergedExactRows N r base P order deleted center H coord zero ball expansion
    support receivers regular good outside ?_
  intro g w hw hr b x hx i hbad
  obtain ⟨T, u, hne, ht, hu, heq⟩ := receive g w hw hr b x hx i
  rw [heq] at hbad
  have hT : T ∈ H w b := by
    simpa only [add_sub_cancel_right] using (H w b).sub_mem hbad hu
  exact hne (towerFormalNoTorsion N (H w b) (coord w b) (zero w b) (ball w b)
    (expansion w b) T hT ht)

#print axioms towerMergedReceiveRows
end Q484.HeightGrid
