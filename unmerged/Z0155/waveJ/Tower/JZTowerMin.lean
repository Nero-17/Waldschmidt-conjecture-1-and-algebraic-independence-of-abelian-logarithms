import JZTowerArch

namespace Q484.HeightGrid
open scoped Classical

theorem towerArchCommonRadius {B : Type} [Fintype B]
    (E : B → Type) [∀ b, NormedAddCommGroup (E b)]
    (lattice : ∀ b, AddSubgroup (E b))
    (isolated : ∀ b, ∃ U : Set (E b), IsOpen U ∧ (0 : E b) ∈ U ∧
      ∀ v ∈ lattice b, v ∈ U → v = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b, ∀ v ∈ lattice b, v ≠ 0 → δ ≤ ‖v‖ := by
  have localRadius : ∀ b, ∃ r : ℝ, 0 < r ∧ ∀ v ∈ lattice b, v ≠ 0 → r ≤ ‖v‖ := by
    intro b
    obtain ⟨U, ho, hz, hu⟩ := isolated b
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho 0 hz
    refine ⟨r, hr, ?_⟩
    intro v hv hn
    exact le_of_not_gt fun h => hn (hu v hv (hsub (by
      rw [Metric.mem_ball, dist_zero_right]
      exact h)))
  choose r hr hbound using localRadius
  let radii := insert (1 : ℝ) (Finset.univ.image r)
  have hne : radii.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨radii.min' hne, ?_, ?_⟩
  · have hm := radii.min'_mem hne
    rcases Finset.mem_insert.mp hm with h | h
    · exact h.symm ▸ (zero_lt_one : (0 : ℝ) < 1)
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp h
    exact hb ▸ hr b
  · intro b v hv hn
    exact (Finset.min'_le radii (r b)
      (Finset.mem_insert.mpr (Or.inr (Finset.mem_image_of_mem r (Finset.mem_univ b))))).trans
        (hbound b v hv hn)

theorem towerArchCommonRows {B I : Type} [Fintype B] [Fintype I]
    (E X : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
    [∀ b, PseudoMetricSpace (X b)] (lattice : ∀ b, AddSubgroup (E b))
    (isolated : ∀ b, ∃ U : Set (E b), IsOpen U ∧ (0 : E b) ∈ U ∧
      ∀ v ∈ lattice b, v ∈ U → v = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b (proj : I → X b) (z : X b) (N : ℝ), 0 < N →
      (∀ i j, i ≠ j → ∃ v : E b, ‖v‖ = dist (proj i) (proj j) ∧
        N • v ∈ lattice b ∧ N • v ≠ 0) →
      (Finset.univ.filter (fun i => dist (proj i) z < δ / (2 * N))).card ≤ 1 := by
  obtain ⟨δ, hδ, hmin⟩ := towerArchCommonRadius E lattice isolated
  exact ⟨δ, hδ, fun b proj z N hN =>
    towerArchLatticeRows proj z δ N hN (lattice b) (hmin b)⟩

end Q484.HeightGrid
