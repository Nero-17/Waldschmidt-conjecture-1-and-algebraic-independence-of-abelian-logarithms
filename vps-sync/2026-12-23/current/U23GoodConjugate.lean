import JPhysicalBoundary
open Filter Q484.MovingCompare Q484.Scales
namespace Q484.Unnumbered20
open Q484.Local Q484.Division NumberField
open Q484.ExtensionsFull
open scoped NumberField
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical
set_option maxHeartbeats 9500000
set_option maxRecDepth 8192


open Q484.Perimeter

open Q484.Compression Q484.Main Q484.Corners Q484.Stopping

theorem u23_good_conjugate {F L I H : Type} [Field F] [NumberField F]
    [Fintype L] [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    (n m N ℓ A digits ρ t : ℕ) (B budget : ℝ)
    (places : Finset (Ideal (𝓞 F)))
    (reps : Ideal (𝓞 F) → L → Finset (F →ₐ[ℚ] ℂ))
    (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → SliceArray n m N ℓ ℂ)
    (lift : Ideal (𝓞 F) → L → F) :
    let good := fun v i σ => σ ∈ reps v i ∪ (reps v i).image conjEmbedding
    let coord := stationRead (H := n) (m := m) (N := N) (s := ℓ) entryRead
    (∀ v ∈ places, ∀ i σ, good v i σ → ∀ a b,
      Y v i (conjEmbedding σ) a b = star (Y v i σ a b)) →
    (∀ v ∈ places, ∀ i σ, good v i σ →
      RegisterModel H I n m N ℓ A digits ρ B budget 0 (Y v i σ)) →
    ∃ W : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → SliceArray n m N ℓ ℂ,
      (∀ v i σ a b, W v i (conjEmbedding σ) a b = star (W v i σ a b)) ∧
      (∀ v ∈ places, ∀ i σ, good v i σ → W v i σ = Y v i σ) ∧
      (∀ v i σ, ¬ (v ∈ places ∧ good v i σ) → W v i σ = 0) ∧
      (∀ v ∈ places, ∀ i σ, good v i σ →
        RegisterModel H I n m N ℓ A digits ρ B budget 0 (W v i σ)) ∧
      (∑ v ∈ places, ∑ i : L, ∑ σ ∈ Finset.univ.filter (good v i),
        σ (lift v i) • sampleTensorFrob coord t (fun ab => W v i σ ab.1 ab.2)) =
      (∑ v ∈ places, ∑ i : L, ∑ σ ∈ Finset.univ.filter (good v i),
        σ (lift v i) • sampleTensorFrob coord t (fun ab => Y v i σ ab.1 ab.2)) := by
  intro good coord hy model
  have stable : ∀ v i σ, good v i σ → good v i (conjEmbedding σ) := by
    intro v i σ h
    rcases Finset.mem_union.mp h with hh|hh
    · exact Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ hh))
    · obtain ⟨τ,hτ,rfl⟩ := Finset.mem_image.mp hh
      rw [conjEmbedding_twice]
      exact Finset.mem_union.mpr (.inl hτ)
  let W := fun v i σ => if v ∈ places ∧ good v i σ then Y v i σ else 0
  have agree : ∀ v ∈ places, ∀ i σ, good v i σ → W v i σ = Y v i σ :=
    fun _ hv _ _ h => if_pos ⟨hv,h⟩
  refine ⟨W,?_,agree,fun _ _ _ h => if_neg h,?_,?_⟩
  · intro v i σ a b
    by_cases h : v ∈ places ∧ good v i σ
    · rw [agree v h.1 i _ (stable v i σ h.2),agree v h.1 i σ h.2]
      exact hy v h.1 i σ h.2 a b
    · have h' : ¬ (v ∈ places ∧ good v i (conjEmbedding σ)) := by
        intro hh
        exact h ⟨hh.1,by simpa only [conjEmbedding_twice] using stable v i _ hh.2⟩
      simp [W,h,h']
  · intro v hv i σ h
    rw [agree v hv i σ h]
    exact model v hv i σ h
  · refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun σ h => ?_
    rw [agree v hv i σ (Finset.mem_filter.mp h).2]
end Q484.Unnumbered20
