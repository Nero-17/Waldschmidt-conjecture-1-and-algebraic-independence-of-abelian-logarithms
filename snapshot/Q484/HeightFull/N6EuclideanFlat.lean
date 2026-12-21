import Q484.Spectral.N6CanonicalFlux

namespace Q484.HeightFull
open Q484.Spectral

noncomputable def n6EuclideanTarget
    (cost : ∀ (S : Type) [Fintype S], (S → ℂ) →
      ∀ (D : S → Type) [∀ i, Fintype (D i)], ((∀ i, D i) → ℂ) → ℝ) :
    ImageTarget := ⟨ℂ, dist, cost⟩

theorem n6EuclideanFlat (ordinary : ∃ cost, (n6EuclideanTarget cost).ordinary) :
    ∃ T ∈ n6CompleteTargets, ∃ f : ℝ × ℝ → T.Y,
      ∀ x y, T.dist (f x) (f y) = cartesianLength x y := by
  obtain ⟨cost, h⟩ := ordinary
  refine ⟨n6EuclideanTarget cost, ?_, fun x => (⟨x.1,x.2⟩ : ℂ), ?_⟩
  · exact ⟨h, (inferInstance : MetricSpace ℂ), (inferInstance : CompleteSpace ℂ),
      (inferInstance : Nonempty ℂ), fun _ _ => rfl⟩
  · intro x y
    change dist (⟨x.1,x.2⟩ : ℂ) (⟨y.1,y.2⟩ : ℂ) = _
    rw [dist_eq_norm, Complex.norm_def, Complex.normSq_apply, cartesianLength]
    simp only [Complex.sub_re, Complex.sub_im, sq]

theorem n6EuclideanPlane (ordinary : ∃ cost, (n6EuclideanTarget cost).ordinary) :
    Nonempty N6Plane :=
  n6PlanePullback _ n6CompleteData (n6EuclideanFlat ordinary)

#print axioms n6EuclideanFlat
#print axioms n6EuclideanPlane
end Q484.HeightFull
