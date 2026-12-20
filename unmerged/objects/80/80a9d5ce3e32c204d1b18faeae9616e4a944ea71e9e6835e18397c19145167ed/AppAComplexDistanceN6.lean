import Q484.Unnumbered.AppAEuclideanN6
import Q484.MovingCompare.ChainBasis
namespace Q484.Tensor
open Q484.MovingCompare

theorem appAComplexDistanceN6 {κ ι : Type} [Fintype κ] [Fintype ι] {n : ℕ}
    (e : Option κ ≃ ι) (W : Submodule ℚ (ι → ℚ))
    (v : Module.Basis (Fin n) ℤ (lattice W)) (x : ι → ℂ) {ε : ℝ}
    (hd : Metric.infDist (WithLp.toLp 2 x : EuclideanSpace ℂ ι)
      (complexSpace W : Set _) ≤ ε) :
    Metric.infDist (WithLp.toLp 2 (fun i => x (e i)) : EuclideanSpace ℂ (Option κ))
      ((appAEuclideanMapN6 (fun j i => (v j).val (e i))).range : Set _) ≤ ε := by
  classical
  obtain ⟨y,hy,he⟩ := (complexSpace W).closed_of_finiteDimensional.exists_infDist_eq_dist
    ⟨0,(complexSpace W).zero_mem⟩ (WithLp.toLp 2 x)
  rw [he,dist_eq_norm] at hd
  let s := fun j => (latticeComplexBasis v).repr ⟨y,hy⟩ j
  have hs (r : ι) : ∑ j, s j * ((v j).val r : ℂ) = y r := by
    have h := congrArg (complexSpace W).subtype ((latticeComplexBasis v).sum_repr ⟨y,hy⟩)
    simp only [map_sum,map_smul] at h
    have hh := congrArg (EuclideanSpace.proj r : EuclideanSpace ℂ ι →L[ℂ] ℂ) h
    simp only [map_sum,map_smul,latticeComplexBasis,Module.Basis.mk_apply] at hh
    exact hh
  let a := fun j i => (v j).val (e i)
  refine (Metric.infDist_le_dist_of_mem
    (show appAEuclideanMapN6 a s ∈ (appAEuclideanMapN6 a).range from ⟨s,rfl⟩)).trans ?_
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  rw [EuclideanSpace.norm_eq] at hd
  apply le_trans _ hd
  apply Real.sqrt_le_sqrt
  apply le_of_eq
  apply Fintype.sum_equiv e
  intro i
  change ‖x (e i) - ∑ j, s j * ((v j).val (e i) : ℂ)‖ ^ 2 = ‖x (e i) - y (e i)‖ ^ 2
  rw [hs]

#print axioms appAComplexDistanceN6
end Q484.Tensor

