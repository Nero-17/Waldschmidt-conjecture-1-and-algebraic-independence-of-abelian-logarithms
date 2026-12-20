import Q484.HeightFull.MarkedUnitAtlas

namespace Q484.Height.MarkedUnit

theorem exists_normalized_chart {G I F L : Type} [Finite I] [Field F] [NormedField L]
    (v : G → I → F) (hv : ∀ y, ∃ i, v y i ≠ 0) (σ : F →+* L) :
    ∃ chart : G → I, (∀ y, v y (chart y) ≠ 0) ∧
      ∀ y i, ‖σ (v y i / v y (chart y))‖ ≤ 1 := by
  classical
  letI := Fintype.ofFinite I
  have h : ∀ y, ∃ j, v y j ≠ 0 ∧ ∀ i, ‖σ (v y i / v y j)‖ ≤ 1 := by
    intro y
    obtain ⟨k,hk⟩ := hv y
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖σ (v y i)‖)
      ⟨k,Finset.mem_univ k⟩
    have hp : 0 < ‖σ (v y j)‖ :=
      lt_of_lt_of_le (norm_pos_iff.mpr ((map_ne_zero σ).mpr hk)) (hj k (Finset.mem_univ k))
    refine ⟨j,(map_ne_zero σ).mp (norm_pos_iff.mp hp),?_⟩
    intro i
    rw [map_div₀, norm_div, div_le_iff₀ hp, one_mul]
    exact hj i (Finset.mem_univ i)
  choose chart hn hb using h
  exact ⟨chart, hn, hb⟩

#print axioms exists_normalized_chart
end Q484.Height.MarkedUnit
