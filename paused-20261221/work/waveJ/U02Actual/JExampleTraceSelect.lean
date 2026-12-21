import Q484.ExtensionsFull.Trace
import Q484.ExtensionsFull.Conj
namespace Q484.Unnumbered20
open Q484.ExtensionsFull Q484.Criterion NumberField
open scoped Classical NumberField
set_option maxHeartbeats 1000000

theorem exampleTraceSelectN6 {F H I : Type} [Field F] [NumberField F]
    [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    {n m N ℓ A digits ρ : ℕ} {B budget ε : ℝ}
    (reps : Finset (F →ₐ[ℚ] ℂ))
    (hd : Disjoint reps (reps.image conjEmbedding))
    (sample : SliceArray n m N ℓ F)
    (h : ∀ σ ∈ reps, RegisterModel H I n m N ℓ A digits ρ B budget ε (sample.map σ)) :
    ∃ Y : (F →ₐ[ℚ] ℂ) → SliceArray n m N ℓ ℂ,
      (∀ σ ∈ reps, ∀ r c, Y (conjEmbedding σ) r c = star (Y σ r c)) ∧
      ∀ σ ∈ reps ∪ reps.image conjEmbedding,
        RegisterModel H I n m N ℓ A digits ρ B budget 0 (Y σ) ∧
        ∀ r c, ‖σ (sample r c) - Y σ r c‖ ≤ ε := by
  obtain ⟨Z,hZ⟩ := select_exact (fun σ => σ ∈ reps)
    (fun σ => sample.map σ) ε h
  let Y := fun σ : F →ₐ[ℚ] ℂ => if σ ∈ reps then Z σ
    else (Z (conjEmbedding σ)).map (starRingEnd ℂ)
  have rep (σ) (hσ : σ ∈ reps) : Y σ = Z σ := if_pos hσ
  have pair (σ) (hσ : σ ∈ reps) :
      Y (conjEmbedding σ) = (Z σ).map (starRingEnd ℂ) := by
    have hn : conjEmbedding σ ∉ reps := fun hm =>
      Finset.disjoint_left.mp hd hm (Finset.mem_image.mpr ⟨σ,hσ,rfl⟩)
    unfold Y
    rw [if_neg hn, conjEmbedding_twice]
  refine ⟨Y, ?_, ?_⟩
  · intro σ hσ r c
    rw [pair σ hσ, rep σ hσ]
    rfl
  intro τ hτ
  rcases Finset.mem_union.mp hτ with ht | ht
  · rw [rep τ ht]
    exact hZ τ ht
  obtain ⟨σ,hσ,rfl⟩ := Finset.mem_image.mp ht
  rw [pair σ hσ]
  refine ⟨registerModel_conj (hZ σ hσ).1, ?_⟩
  intro r c
  change ‖star (σ (sample r c)) - star (Z σ r c)‖ ≤ ε
  rw [← star_sub, norm_star]
  exact (hZ σ hσ).2 r c
#print axioms exampleTraceSelectN6
end Q484.Unnumbered20
