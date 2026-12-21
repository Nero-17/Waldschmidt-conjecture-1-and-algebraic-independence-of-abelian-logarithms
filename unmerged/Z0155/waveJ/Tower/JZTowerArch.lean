import JYTowerOrbit

namespace Q484.HeightGrid
open scoped Classical

theorem towerArchLatticeRows {I X E : Type} [Fintype I] [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (proj : I → X) (z : X) (δ N : ℝ) (hN : 0 < N)
    (lattice : AddSubgroup E)
    (shortest : ∀ v ∈ lattice, v ≠ 0 → δ ≤ ‖v‖)
    (liftDiff : ∀ i j, i ≠ j → ∃ v : E,
      ‖v‖ = dist (proj i) (proj j) ∧ N • v ∈ lattice ∧ N • v ≠ 0) :
    (Finset.univ.filter (fun i => dist (proj i) z < δ / (2 * N))).card ≤ 1 := by
  apply towerArchOrbitRows proj z δ N
  intro i j hij
  obtain ⟨v, hv, hmem, hne⟩ := liftDiff i j hij
  have h := shortest _ hmem hne
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hN, hv] at h
  exact (div_le_iff₀ hN).mpr (by rw [mul_comm]; exact h)

end Q484.HeightGrid
