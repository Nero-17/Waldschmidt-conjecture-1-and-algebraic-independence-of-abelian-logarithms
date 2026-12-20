import JLGeoBallCenter
open NumberField
namespace Q484.Refs25

theorem finitePlace_local_centers {K : Type} [Field K] [NumberField K]
    (s : Finset (FinitePlace K)) (center : ∀ v : FinitePlace K, v.maximalIdeal.adicCompletion K)
    (radius : FinitePlace K → ℝ) (hv : ∀ v ∈ s, ∃ b : K, b ≠ 0 ∧ v b = radius v) :
    ∃ y : FinitePlace K → K, ∀ v ∈ s, ∀ x : K, v (x - y v) ≤ radius v ↔
        ‖FinitePlace.embedding v.maximalIdeal x - center v‖ ≤ radius v := by
  have hr : ∀ v ∈ s, 0 < radius v := by
    intro v hs
    obtain ⟨b,hb,he⟩ := hv v hs
    rw [← he]
    exact v.val.pos hb
  obtain ⟨y,hy⟩ := finitePlaces_dense_recenter (K := K)
    (F := fun v : FinitePlace K => v.maximalIdeal.adicCompletion K)
    s (fun v x => FinitePlace.embedding v.maximalIdeal x)
    (fun v => IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap K v.maximalIdeal)
    center radius hr
  refine ⟨y, fun v hs x => ?_⟩
  rw [← FinitePlace.norm_embedding_eq v, map_sub]
  simpa only [dist_eq_norm] using hy v hs x
end Q484.Refs25
