import JQTowerGroups
namespace Q484.HeightGrid
open scoped Classical

theorem towerFormalNoTorsion {G K : Type} [AddCommGroup G] [NormedField K]
    (N : ℕ) (H : AddSubgroup G) (coord : G → K)
    (zero : ∀ z ∈ H, coord z = 0 → z = 0)
    (ball : ∀ z ∈ H, ‖coord z‖ < ‖(N : K)‖)
    (expansion : ∀ z ∈ H, N • z = 0 → ‖(N : K) * coord z‖ ≤ ‖coord z‖ ^ 2) :
    ∀ z ∈ H, N • z = 0 → z = 0 := by
  intro z hz hn
  apply zero z hz
  by_contra h
  have hle := expansion z hz hn
  rw [norm_mul, sq] at hle
  exact (not_lt_of_ge hle) (mul_lt_mul_of_pos_right (ball z hz) (norm_pos_iff.mpr h))

theorem towerFiniteOrbitRows {G I : Type} [AddCommGroup G] [Fintype I]
    (proj : I → G) (inj : Function.Injective proj) (N : ℕ)
    (tors : ∀ i j, N • (proj i - proj j) = 0)
    (H : AddSubgroup G) (hfree : ∀ z ∈ H, N • z = 0 → z = 0) (x : G) :
    (Finset.univ.filter (fun i => proj i - x ∈ H)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  apply inj
  apply sub_eq_zero.mp
  apply hfree _ _ (tors i j)
  simpa only [sub_sub_sub_cancel_right] using
    H.sub_mem (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

theorem towerArchOrbitRows {I X : Type} [Fintype I] [PseudoMetricSpace X]
    (proj : I → X) (z : X) (δ N : ℝ)
    (sep : ∀ i j, i ≠ j → δ / N ≤ dist (proj i) (proj j)) :
    (Finset.univ.filter (fun i => dist (proj i) z < δ / (2 * N))).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  by_contra hne
  have h := (sep i j hne).trans (dist_triangle (proj i) z (proj j))
  rw [dist_comm z (proj j)] at h
  rw [mul_comm (2 : ℝ) N, div_mul_eq_div_div] at hi' hj'
  linarith

theorem towerDeletedRows {B D I : Type} [Fintype B]
    (deleted : B → Finset D) (rows : B → D → Finset I)
    (hone : ∀ b, ∀ x ∈ deleted b, (rows b x).card ≤ 1) :
    (Finset.univ.biUnion (fun b => (deleted b).biUnion (rows b))).card ≤
      ∑ b, (deleted b).card := by
  refine Finset.card_biUnion_le.trans ?_
  apply Finset.sum_le_sum
  intro b _
  calc
    ((deleted b).biUnion (rows b)).card ≤ ∑ x ∈ deleted b, (rows b x).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ deleted b, 1 := Finset.sum_le_sum fun x hx => hone b x hx
    _ = (deleted b).card := by simp
end Q484.HeightGrid
