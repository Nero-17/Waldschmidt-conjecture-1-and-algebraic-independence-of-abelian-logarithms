import JMNRankTorsion

namespace Q484.TraceNext
open Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull
open Q484.HeightGrid Q484.Upper Q484.Readout
open Q484.Tensor Q484.Criterion Q484.Spectral Q484.Smooth NumberField Q484.Compression
open scoped Classical NumberField

/-- A complex place is represented by its unordered two-element orbit.
The finite set of orbits is allowed to vary with both sample indices. -/
theorem finiteTier_of_complex_orbits {F L : Type} [Field F] [NumberField F]
    (places : Finset (Ideal (𝓞 F))) (radius η : ℝ)
    (orbits : Ideal (𝓞 F) → L → Finset (Finset (F →ₐ[ℚ] ℂ)))
    (complex : ∀ v ∈ places, ∀ i s, s ∈ orbits v i →
      ∃ σ : F →ₐ[ℚ] ℂ, conjEmbedding σ ≠ σ ∧ s = {σ, conjEmbedding σ})
    (weight : ∀ v ∈ places, ∀ i, radius ^ (-η) * (Module.finrank ℚ F : ℝ) ≤
      2 * ((orbits v i).card : ℝ)) :
    ∃ reps : Ideal (𝓞 F) → L → Finset (F →ₐ[ℚ] ℂ),
      (∀ v ∈ places, ∀ i σ, σ ∈ reps v i → conjEmbedding σ ∉ reps v i) ∧
      (∀ v ∈ places, ∀ i, reps v i ∪ (reps v i).image conjEmbedding =
        (orbits v i).biUnion id) ∧
      (∀ v ∈ places, ∀ i, radius ^ (-η) * (Module.finrank ℚ F : ℝ) ≤
        2 * ((reps v i).card : ℝ)) ∧
      ∀ v ∈ places, ∀ i,
        ((Finset.univ \ (reps v i ∪ (reps v i).image conjEmbedding)).card : ℝ) +
          radius ^ (-η) * (Module.finrank ℚ F : ℝ) ≤
          (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ) := by
  classical
  have inv (σ : F →ₐ[ℚ] ℂ) : conjEmbedding (conjEmbedding σ) = σ := by
    apply AlgHom.ext
    intro x
    change star (star (σ x)) = σ x
    exact star_star _
  have orbit (v) (hv : v ∈ places) (i s) (hs : s ∈ orbits v i)
      (τ : F →ₐ[ℚ] ℂ) (ht : τ ∈ s) :
      conjEmbedding τ ≠ τ ∧ s = {τ, conjEmbedding τ} := by
    obtain ⟨σ, hσ, rfl⟩ := complex v hv i s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨hσ, rfl⟩
    · rw [inv]
      exact ⟨Ne.symm hσ, Finset.pair_comm _ _⟩
  refine finiteTier_select_good_pairs places radius η
    (fun v i => (orbits v i).biUnion id) ?_ ?_ ?_
  · intro v hv i τ ht
    obtain ⟨s, hs, hτ⟩ := Finset.mem_biUnion.mp ht
    refine Finset.mem_biUnion.mpr ⟨s, hs, ?_⟩
    change conjEmbedding τ ∈ s
    rw [(orbit v hv i s hs τ hτ).2]
    simp
  · intro v hv i τ ht
    obtain ⟨s, hs, hτ⟩ := Finset.mem_biUnion.mp ht
    exact (orbit v hv i s hs τ hτ).1
  · intro v hv i
    have dis : (orbits v i : Set (Finset (F →ₐ[ℚ] ℂ))).PairwiseDisjoint id := by
      intro s hs t ht hne
      apply Finset.disjoint_left.mpr
      intro τ hτ hτ'
      exact hne ((orbit v hv i s hs τ hτ).2.trans (orbit v hv i t ht τ hτ').2.symm)
    have count : ((orbits v i).biUnion id).card = (orbits v i).card * 2 := by
      rw [Finset.card_biUnion dis]
      calc
        _ = ∑ _s ∈ orbits v i, (2 : ℕ) := by
          apply Finset.sum_congr rfl
          intro s hs
          obtain ⟨σ, hσ, rfl⟩ := complex v hv i s hs
          exact Finset.card_pair (Ne.symm hσ)
        _ = _ := by simp
    rw [count, Nat.cast_mul, Nat.cast_ofNat, mul_comm _ (2 : ℝ)]
    exact weight v hv i

end Q484.TraceNext
