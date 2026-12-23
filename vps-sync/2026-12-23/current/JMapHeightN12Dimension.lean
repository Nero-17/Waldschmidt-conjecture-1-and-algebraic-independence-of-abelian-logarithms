import Q484.Criterion.Orbit
namespace Q484.Criterion
open Filter Topology

theorem n12Dimension {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {l : Filter α} (W : α → Submodule ℂ E)
    (Z : Fin 2 → E) (first coordinate : E →ₗ[ℂ] ℂ)
    (nonzero : first (Z 1) ≠ 0) (same : first (Z 0) = first (Z 1))
    (diff : coordinate (Z 0) ≠ coordinate (Z 1))
    (Y : α → Fin 2 → E) (mem : ∀ n i, Y n i ∈ W n)
    (err : ∀ i, Tendsto (fun n => ‖Z i - Y n i‖) l (𝓝 0)) :
    ∀ᶠ n in l, 2 ≤ Module.finrank ℂ (W n) := by
  refine eventualOrbitRank W (Z := Z) ?_ Y mem err
  refine linearIndependent_fin2.mpr ⟨?_,?_⟩
  · intro h
    exact nonzero (by rw [h, map_zero])
  · intro c hc
    have h := congrArg first hc
    rw [map_smul, smul_eq_mul, same] at h
    have hc1 : c = 1 := mul_right_cancel₀ nonzero (h.trans (one_mul _).symm)
    rw [hc1, one_smul] at hc
    exact diff (congrArg coordinate hc.symm)
end Q484.Criterion
