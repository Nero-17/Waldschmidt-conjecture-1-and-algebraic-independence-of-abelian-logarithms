import Q484.HeightFull.MarkedUnitMapWindow
import Q484.HeightFull.MarkedCurvePoints

namespace Q484.HeightFull
open Q484.Height.MarkedUnit
open scoped Classical
variable {L F M H I : Type} [Field L] [Field F] [NormedField M] [Algebra L F]
  [AddCommGroup H] {J : I → Type} {W : WeierstrassCurve.Affine L}
  {V : WeierstrassCurve.Affine F}

theorem actualChainJoinWindow (j : W.Point →+ V.Point) (φ : H →+ V.Point)
    (cover : ∀ a, j a ∈ Set.range φ)
    (aff : H →+ (W.baseChange F).Point) (coord : ∀ a, markedX (φ a) = markedX (aff a))
    (q : ∀ i, J i → W.Point) (r : ∀ i, J i → H) (he : ∀ i k, φ (r i k) = j (q i k))
    (win : ∀ i, J i → Fin 3 → W.Point) :
    ∃ t : ∀ i, J i → Fin 3 → H, (∀ i k l, φ (t i k l) = j (win i k l)) ∧
    ∀ (τ : F →+* M) (b : ℝ) (x : I → H),
    ∀ i k, (∀ w ∈ slopeWindow (r i k) (t i k), x i+w ≠ 0 →
      ‖τ (markedX (aff (x i+w)))‖ ≤ b^12) →
    ∀ w ∈ slopeWindow (j (q i k)) (j ∘ win i k),
      φ (x i)+w ≠ 0 → ‖τ (markedX (φ (x i)+w))‖ ≤ b^12 := by
  choose f hf using cover
  refine ⟨fun i k => f ∘ win i k, fun i k l => hf _, ?_⟩
  intro τ b x i k last w hw hn
  have eq := image_slopeWindow φ (r i k) (f ∘ win i k)
  rw [he,show φ ∘ (f ∘ win i k) = j ∘ win i k from funext fun l => hf _] at eq
  obtain ⟨z,hz,rfl⟩ := (show w ∈ φ '' (↑(slopeWindow (r i k) (f ∘ win i k)) : Set H)
    from eq.symm ▸ (show w ∈ (↑(slopeWindow (j (q i k)) (j ∘ win i k)) : Set V.Point) from hw))
  rw [← map_add,coord]
  apply last z hz
  intro h
  exact hn (by rw [← map_add,h,map_zero])

#print axioms actualChainJoinWindow
end Q484.HeightFull
