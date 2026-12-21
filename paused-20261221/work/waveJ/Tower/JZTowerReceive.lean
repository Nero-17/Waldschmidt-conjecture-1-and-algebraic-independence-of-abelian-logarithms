import JYTowerOrbit

namespace Q484.HeightGrid
open scoped Classical

theorem towerReceiveAvoidsDeleted {G K : Type} [AddCommGroup G] [NormedField K]
    (N : ℕ) (H : AddSubgroup G) (coord : G → K)
    (zero : ∀ z ∈ H, coord z = 0 → z = 0)
    (ball : ∀ z ∈ H, ‖coord z‖ < ‖(N : K)‖)
    (expansion : ∀ z ∈ H, N • z = 0 → ‖(N : K) * coord z‖ ≤ ‖coord z‖ ^ 2)
    {T u : G} (hne : T ≠ 0) (ht : N • T = 0) (hu : u ∈ H)
    (deleted : Finset G) (hd : ∀ b ∈ deleted, b ∈ H) :
    ∀ b ∈ deleted, T + u - b ∉ H := by
  intro b hb hbad
  have hsum : T + u ∈ H := by
    simpa only [sub_add_cancel] using H.add_mem hbad (hd b hb)
  have hT : T ∈ H := by
    simpa only [add_sub_cancel_right] using H.sub_mem hsum hu
  exact hne (towerFormalNoTorsion N H coord zero ball expansion T hT ht)

theorem towerReceiveBadRowsEmpty {G K I B : Type} [AddCommGroup G] [NormedField K]
    [Fintype I] (N : ℕ) (H : AddSubgroup G) (coord : G → K)
    (zero : ∀ z ∈ H, coord z = 0 → z = 0)
    (ball : ∀ z ∈ H, ‖coord z‖ < ‖(N : K)‖)
    (expansion : ∀ z ∈ H, N • z = 0 → ‖(N : K) * coord z‖ ≤ ‖coord z‖ ^ 2)
    (proj : I → G) (hne : ∀ i, proj i ≠ 0) (ht : ∀ i, N • proj i = 0)
    (shift : B → I → G) (hu : ∀ j i, shift j i ∈ H)
    (deleted : B → Finset G) (hd : ∀ j, ∀ b ∈ deleted j, b ∈ H) :
    (Finset.univ.filter fun i => ∃ j, ∃ b ∈ deleted j, proj i + shift j i - b ∈ H) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨j, b, hb, hbad⟩ := (Finset.mem_filter.mp hi).2
  exact towerReceiveAvoidsDeleted N H coord zero ball expansion
    (hne i) (ht i) (hu j i) (deleted j) (hd j) b hb hbad

end Q484.HeightGrid
