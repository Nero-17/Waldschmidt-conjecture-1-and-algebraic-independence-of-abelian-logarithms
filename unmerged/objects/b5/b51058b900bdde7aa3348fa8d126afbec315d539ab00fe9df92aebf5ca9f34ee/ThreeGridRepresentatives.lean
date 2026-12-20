import Q484.ExtensionsFull.Paired

namespace Q484.MixedSlots
open Q484.ExtensionsFull Q484.Criterion Module
open scoped Classical

theorem threeGridRepresentatives
    {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K]
    [Algebra L K] [Algebra L ℂ] [FiniteDimensional L K]
    (imag : L) (himag : imag ^ 2 = -1)
    {threshold : ℝ} (h : threshold * (finrank ℚ L : ℝ) ≤ 2)
    (node : (K →ₐ[ℚ] ℂ) → Prop)
    (good : ∀ φ : K →ₐ[L] ℂ, node (φ.restrictScalars ℚ)) :
    let reps := Finset.univ.image (fun φ : K →ₐ[L] ℂ => φ.restrictScalars ℚ)
    (∀ φ ∈ reps, conjEmbedding φ ∉ reps) ∧
    threshold * (finrank ℚ K : ℝ) ≤ 2 * (reps.card : ℝ) ∧
    (∀ φ ∈ reps, ∀ x : L, φ (algebraMap L K x) = algebraMap L ℂ x) ∧
    (∀ φ ∈ reps, node φ) := by
  intro reps
  have he : algebraMap L ℂ imag ^ 2 = Complex.I ^ 2 := by
    rw [← map_pow, himag, map_neg, map_one, Complex.I_sq]
  obtain ⟨x,hx⟩ : ∃ x : L, algebraMap L ℂ x = Complex.I := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
    · exact ⟨imag,h⟩
    · exact ⟨-imag,by rw [map_neg,h,neg_neg]⟩
  have hn : star (algebraMap L ℂ x) ≠ algebraMap L ℂ x := by
    rw [hx]
    intro h
    have hi := congrArg Complex.im h
    norm_num at hi
  obtain ⟨sep,weight⟩ := fixedRepresentatives (K := K) x hn h
  refine ⟨sep,weight,?_,?_⟩
  · intro φ hφ y
    obtain ⟨ψ,_,rfl⟩ := Finset.mem_image.mp hφ
    exact ψ.commutes y
  · intro φ hφ
    obtain ⟨ψ,_,rfl⟩ := Finset.mem_image.mp hφ
    exact good ψ

#print axioms threeGridRepresentatives
end Q484.MixedSlots
