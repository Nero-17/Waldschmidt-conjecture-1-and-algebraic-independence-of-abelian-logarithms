import U23ChosenModelFrob
import Q484.Local.MaximalDen

namespace Q484.ExtensionsFull
open Q484.Criterion Q484.Tensor Q484.Smooth Q484.Spectral Q484.Compression Q484.Quant
open Q484.Local NumberField
open scoped Classical

private theorem n10ReadNorm {n m N ℓ : ℕ}
    (x y : EuclideanSpace ℂ (ReadIndex n m N ℓ))
    (h : ∀ r c, stationRead (sliceRead n m N ℓ) r c y =
      star (stationRead (sliceRead n m N ℓ) r c x)) :
    ‖x‖ = ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply congrArg Real.sqrt
  apply Finset.sum_congr rfl
  rintro ⟨r,c⟩ _
  have he := h r c
  simp only [stationRead_sliceRead] at he
  rw [he, norm_star]

set_option maxHeartbeats 1800000 in
theorem n10FixedReadConjugation {F L V : Type} [Field F] [NumberField F]
    {n m N ℓ t : ℕ} {P R b W : ℝ}
    (ht : 1 ≤ t) (hp : 0 < P) (hr : 8 ≤ R) (hw : 0 ≤ W)
    (grid : (t : ℝ) * Real.logb 2 (2 + Real.sqrt (Fintype.card (ReadIndex n m N ℓ)) *
      (2 : ℝ)^W) ≤ P * R ^ b)
    (places : Finset V) (sample : V → L → SliceArray n m N ℓ F)
    (reps : V → L → Finset (F →ₐ[ℚ] ℂ))
    (hdis : ∀ v ∈ places, ∀ i, Disjoint (reps v i) ((reps v i).image conjEmbedding)) :
    ∃ (X : V → L → ReadIndex n m N ℓ → F) (den : V → L → Ideal (𝓞 F)),
      (∀ v i, X v i = readMatrix (sample v i)) ∧
      (∀ v i, den v i = maximalDen (X v i)) ∧
      (∀ v i j, IdealClears (den v i) (X v i j)) ∧
      ∀ D : ℝ, b ≤ D →
      ∀ (H I : Type) [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
        (A digits ρ : ℕ) (B budget : ℝ),
      (∀ v ∈ places, ∀ i σ, σ ∈ reps v i →
        RegisterModel H I n m N ℓ A digits ρ B budget ((2 : ℝ)^(-(P * R ^ (D + 1))))
          ((sample v i).map σ)) →
      ∃ Y : V → L → (F →ₐ[ℚ] ℂ) → SliceArray n m N ℓ ℂ,
        ∀ v ∈ places, ∀ i σ, σ ∈ reps v i ∪ (reps v i).image conjEmbedding →
          let err := fun τ : F →ₐ[ℚ] ℂ => sliceVector ((sample v i).map τ) - sliceVector (Y v i τ)
          RegisterModel H I n m N ℓ A digits ρ B budget 0 (Y v i σ) ∧
          (∀ a c, Y v i (conjEmbedding σ) a c = star (Y v i σ a c)) ∧
          (∀ r c, stationRead (sliceRead n m N ℓ) r c (sliceVector (Y v i σ)) =
            entryRead r c (readMatrix (Y v i σ))) ∧
          (∀ r c, stationRead (sliceRead n m N ℓ) r c (err σ) =
            σ (X v i (r,c)) - readMatrix (Y v i σ) (r,c)) ∧
          (∀ r c, stationRead (sliceRead n m N ℓ) r c (err (conjEmbedding σ)) =
            star (stationRead (sliceRead n m N ℓ) r c (err σ))) ∧
          ‖err σ‖ = ‖err (conjEmbedding σ)‖ ∧
          ‖err σ‖ ≤ (2 : ℝ)^(-(P * R ^ D)) ∧
          ‖err (conjEmbedding σ)‖ ≤ (2 : ℝ)^(-(P * R ^ D)) := by
  refine ⟨fun v i => readMatrix (sample v i), fun v i => maximalDen (readMatrix (sample v i)),
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ j => maximalDen_clears _ j, ?_⟩
  intro D hb H I _ _ _ _ A digits ρ B budget model
  obtain ⟨Y,hy⟩ := u23_chosen_model_frob ht hp hr hb hw grid places sample reps hdis model
  refine ⟨Y, ?_⟩
  intro v hv i σ hs err
  obtain ⟨hm,he,hc,hsr⟩ := hy v hv i σ hs
  have conjugate : ∀ r c, stationRead (sliceRead n m N ℓ) r c (err (conjEmbedding σ)) =
      star (stationRead (sliceRead n m N ℓ) r c (err σ)) := by
    intro r c
    simp only [stationRead_sliceRead]
    let z := sliceCoords n m N ℓ (r,c)
    change conjEmbedding σ (sample v i (z.1,z.2.1) z.2.2) -
      Y v i (conjEmbedding σ) (z.1,z.2.1) z.2.2 =
      star (σ (sample v i (z.1,z.2.1) z.2.2) - Y v i σ (z.1,z.2.1) z.2.2)
    rw [conjEmbedding_apply, hc, star_sub]
  have eq := n10ReadNorm (n := n) (m := m) (N := N) (ℓ := ℓ) (err σ)
    (err (conjEmbedding σ)) conjugate
  refine ⟨hm,hc,hsr,?_,conjugate,eq,he,eq.ge.trans he⟩
  intro r c
  rw [stationRead_sliceRead]
  rfl

#print axioms n10FixedReadConjugation
end Q484.ExtensionsFull
