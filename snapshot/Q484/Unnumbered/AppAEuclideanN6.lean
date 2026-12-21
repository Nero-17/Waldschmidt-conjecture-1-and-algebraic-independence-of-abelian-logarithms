import Q484.Unnumbered.AppADistanceN6

namespace Q484.Tensor

noncomputable def appAEuclideanMapN6 {κ : Type} [Fintype κ] {r : ℕ}
    (a : Fin r → Option κ → ℤ) :
    (Fin r → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Option κ) where
  toFun s := WithLp.toLp 2 (appACoordinatesN6 a s)
  map_add' s t := by rw [map_add]; rfl
  map_smul' c s := by rw [map_smul]; rfl

theorem appAEuclideanN6 {κ : Type} [Fintype κ] {r : ℕ}
    (a : Fin r → Option κ → ℤ) (x : Option κ → ℂ) {ε : ℝ}
    (hd : Metric.infDist (WithLp.toLp 2 x : EuclideanSpace ℂ (Option κ))
      ((appAEuclideanMapN6 a).range : Set _) ≤ ε) :
    Metric.infDist x ((appACoordinatesN6 a).range : Set _) ≤ ε ∧
    ∃ s : Fin r → ℂ, ‖WithLp.toLp 2 x - appAEuclideanMapN6 a s‖ ≤ ε ∧
      ∀ i, ‖x i - ∑ j, s j * (a j i : ℂ)‖ ≤ ε := by
  classical
  let v : EuclideanSpace ℂ (Option κ) := WithLp.toLp 2 x
  have hc := (appAEuclideanMapN6 a).range.closed_of_finiteDimensional
  obtain ⟨w,hw,he⟩ := hc.exists_infDist_eq_dist
    ⟨0,(appAEuclideanMapN6 a).range.zero_mem⟩ v
  obtain ⟨s,rfl⟩ := (show ∃ s, appAEuclideanMapN6 a s = w from hw)
  have hb := he.ge.trans hd
  rw [dist_eq_norm] at hb
  have hi (i : Option κ) : ‖(x - appACoordinatesN6 a s) i‖ ≤ ε :=
    (PiLp.norm_apply_le (v - appAEuclideanMapN6 a s) i).trans hb
  refine ⟨?_,s,hb,hi⟩
  refine (Metric.infDist_le_dist_of_mem
    (show appACoordinatesN6 a s ∈ (appACoordinatesN6 a).range from ⟨s,rfl⟩)).trans ?_
  rw [dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hb)).mpr hi

#print axioms appAEuclideanN6
end Q484.Tensor
