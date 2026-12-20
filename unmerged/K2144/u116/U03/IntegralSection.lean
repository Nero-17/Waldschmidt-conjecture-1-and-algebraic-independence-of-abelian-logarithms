import Q484.Unnumbered.Intrinsic

open Module Filter
namespace Q484.Unnumbered
noncomputable section

variable {b : ℕ} (B : Basis (Fin b) ℝ (EuclideanSpace ℝ (Fin b)))
  (W : Submodule ℝ (EuclideanSpace ℝ (Fin b)))

def integralSection := ZLattice.comap ℝ (Submodule.span ℤ (Set.range B)) W.subtype

instance sectionDiscrete : DiscreteTopology (integralSection B W) := by
  unfold integralSection
  apply ZLattice.comap_discreteTopology
  · exact W.subtypeₗᵢ.continuous
  · exact W.subtype_injective

theorem sectionFull {s : Set (EuclideanSpace ℝ (Fin b))}
    (hs : s ⊆ Submodule.span ℤ (Set.range B)) (hw : Submodule.span ℝ s = W) :
    IsZLattice ℝ (integralSection B W) := by
  constructor
  apply top_unique
  intro x _
  have hx : (x : EuclideanSpace ℝ (Fin b)) ∈
      (Submodule.span ℝ (integralSection B W : Set W)).map W.subtype := by
    rw [Submodule.map_span]
    have hsub : s ⊆ W.subtype '' (integralSection B W : Set W) := by
      intro y hy
      have hyW : y ∈ W := hw ▸ (Submodule.subset_span hy : y ∈ Submodule.span ℝ s)
      exact ⟨⟨y, hyW⟩, hs hy, rfl⟩
    exact Submodule.span_mono hsub (hw.symm ▸ x.property : (x : EuclideanSpace ℝ (Fin b)) ∈ Submodule.span ℝ s)
  obtain ⟨z, hz, he⟩ := hx
  exact (show z = x from W.subtype_injective he) ▸ hz

theorem sectionScale {s : Set (EuclideanSpace ℝ (Fin b))}
    (hs : s ⊆ Submodule.span ℤ (Set.range B)) (hw : Submodule.span ℝ s = W)
    (D : ℕ → ℝ) (hD : Tendsto D atTop atTop) (k : ℕ) :
    letI := sectionFull B W hs hw
    ∀ᶠ m in atTop, ∀ index : ℕ,
      (∃ v : Basis (Fin (finrank ℝ W)) ℤ (integralSection B W),
        D m ^ ((1:ℝ)/2 + 2*(1/(100*(b:ℝ)*k))*k*finrank ℝ W) *
          basisCost W.subtypeₗᵢ v ≤ (index : ℝ)) →
      D m ^ ((1:ℝ)/2/2 + 2*(1/(100*(b:ℝ)*k))*k*finrank ℝ W) *
        ZLattice.covolume (integralSection B W) ≤ (index : ℝ) := by
  letI := sectionFull B W hs hw
  obtain ⟨_, hu⟩ := intrinsic_budget (η := (1:ℝ)/2) (by norm_num) b
  filter_upwards [hD.eventually hu] with m hm
  intro index
  exact (hm (integralSection B W) W.subtypeₗᵢ
    (2*(1/(100*(b:ℝ)*k))*k*finrank ℝ W) index).1

end
end Q484.Unnumbered
