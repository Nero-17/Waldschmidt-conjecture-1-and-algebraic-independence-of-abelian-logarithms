import JATowerOrbitDeleted
import JATowerExact

namespace Q484.HeightGrid
open scoped Classical

theorem towerMergedExactRows {B D S W : Type} [Fintype B]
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
    (avoid : ∀ g, ∀ w ∈ support g, w ∈ receivers g → ∀ b, ∀ x ∈ deleted b,
      ∀ i : Fin (towerBlockLength N ⌈r ^ 60⌉₊ g),
        base b + (towerBlockIndex N ⌈r ^ 60⌉₊ ⟨g,i⟩).val • P b - center b x ∉ H w b) :
    ∃ bad : ∀ g : Fin (N / ⌈r ^ 60⌉₊), W → Finset (Fin (towerBlockLength N ⌈r ^ 60⌉₊ g)),
      (∀ g w, (bad g w).card ≤ ∑ b, (deleted b).card) ∧
      (∀ g w, w ∉ support g → bad g w = ∅) ∧
      (∀ g w, w ∈ receivers g → bad g w = ∅) ∧
      (∀ g w i, i ∉ bad g w ↔ ∀ u b, ∀ x ∈ deleted b, regular g w u b x i) := by
  obtain ⟨rows, hc, _, hr⟩ := towerOrbitDeletedRows N r base P order deleted center
    H coord zero ball expansion support regular good
  refine towerExactBadFamily (towerBlockLength N ⌈r ^ 60⌉₊) support receivers
    (∑ b, (deleted b).card)
    (fun g w i (u : S) => ∀ b, ∀ x ∈ deleted b, regular g w u b x i) ?_ ?_
  · intro g w hv i u b x hx
    by_cases hw : w ∈ support g
    · exact good g w hw b x hx i (avoid g w hw (hv.resolve_left (not_not.mpr hw)) b x hx i) u
    · exact outside g w hw i u b x hx
  · intro g w hw _
    exact ⟨rows g w, hc g w, hr g w hw⟩

#print axioms towerMergedExactRows
end Q484.HeightGrid
