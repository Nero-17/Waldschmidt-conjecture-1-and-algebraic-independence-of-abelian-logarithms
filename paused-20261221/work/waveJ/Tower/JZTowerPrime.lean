import JYCMUniform
import JZTowerReceive

namespace Q484.HeightGrid
open scoped Classical

theorem towerPrimeToNorm {K : Type} [NormedField K] [IsUltrametricDist K]
    {p N : ℕ} (hp : ‖(p : K)‖ < 1) (hc : p.Coprime N) :
    ‖(N : K)‖ = 1 :=
  Q484.JointCrystal.cm_coprime_norm
    (fun x y => IsUltrametricDist.norm_add_le_max x y) hp hc

theorem towerPrimeReceiveBadRowsEmpty {G K I B : Type} [AddCommGroup G]
    [NormedField K] [IsUltrametricDist K] [Fintype I]
    {p N : ℕ} (hp : ‖(p : K)‖ < 1) (hc : p.Coprime N)
    (H : AddSubgroup G) (coord : G → K)
    (zero : ∀ z ∈ H, coord z = 0 → z = 0)
    (ball : ∀ z ∈ H, ‖coord z‖ < 1)
    (expansion : ∀ z ∈ H, N • z = 0 → ‖(N : K) * coord z‖ ≤ ‖coord z‖ ^ 2)
    (proj : I → G) (hne : ∀ i, proj i ≠ 0) (ht : ∀ i, N • proj i = 0)
    (shift : B → I → G) (hu : ∀ j i, shift j i ∈ H)
    (deleted : B → Finset G) (hd : ∀ j, ∀ b ∈ deleted j, b ∈ H) :
    (Finset.univ.filter fun i => ∃ j, ∃ b ∈ deleted j, proj i + shift j i - b ∈ H) = ∅ := by
  refine towerReceiveBadRowsEmpty N H coord zero ?_ expansion proj hne ht shift hu deleted hd
  intro z hz
  rw [towerPrimeToNorm hp hc]
  exact ball z hz

end Q484.HeightGrid
