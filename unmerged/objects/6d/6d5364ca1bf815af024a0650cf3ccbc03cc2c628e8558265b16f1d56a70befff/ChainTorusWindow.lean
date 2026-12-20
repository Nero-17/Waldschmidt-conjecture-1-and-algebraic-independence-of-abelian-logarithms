import Q484.SingleCrystal.ChainLiftOrbitReceive
import Q484.SingleCrystal.ChainTorusReceive
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Height.MarkedProjection Q484.Height.MarkedUnit Q484.Crystal Finset
open Q484.HeightGrid Q484.Height.SigmaPeriods Real WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 2000000
variable {I J V B F L Cp : Type} {K : I → Type}
    [AddCommGroup B] [Field F] [Field L] [Algebra L F] [NormedField Cp]
    {d N : ℕ} [NeZero N]
local notation "Grid" => (Fin d → ZMod N)

theorem chainTorusWindow {W : WeierstrassCurve.Affine L} {T : WeierstrassCurve.Affine F}
    (j : W.Point →+ T.Point) (φ : B →+ T.Point)
    (cover : ∀ a, j a ∈ Set.range φ)
    (aff : B →+ (W.baseChange F).Point) (coord : ∀ a, markedX (φ a) = markedX (aff a))
    (q : ∀ i, K i → W.Point) (r : ∀ i, K i → B) (he : ∀ i k, φ (r i k) = j (q i k))
    (win : ∀ i, K i → Fin 3 → W.Point)
    (σ : V → F →+* Cp) (p : ℕ) (D : ℝ) (ok : Grid → Prop)
    (base : Grid → I → B) (tor : Grid → ∀ i, K i → F)
    (lift : ∀ v y, ok y → ∀ i k, (∀ w ∈ slopeWindow (j (q i k)) (j ∘ win i k),
      φ (base y i)+w ≠ 0 → ‖σ v (markedX (φ (base y i)+w))‖ ≤ (p:ℝ)^12) →
      ‖σ v (tor y i k)‖ ≤ exp (66*D)*(p:ℝ)^84 ∧ ‖(σ v (tor y i k))⁻¹‖ ≤ exp (66*D)*(p:ℝ)^84) :
    ∃ aux : ∀ i, K i → Fin 3 → B, ∀ v y, ok y → ∀ i k,
      (∀ w ∈ slopeWindow (r i k) (aux i k),
        ‖σ v (markedX (aff (base y i + w)))‖ ≤ (p:ℝ)^12) →
      ‖σ v (tor y i k)‖ ≤ exp (66*D)*(p:ℝ)^84 ∧ ‖(σ v (tor y i k))⁻¹‖ ≤ exp (66*D)*(p:ℝ)^84 := by
  choose f hf using cover
  refine ⟨fun i k => f ∘ win i k,?_⟩
  intro v y hy i k bound
  apply lift v y hy i k
  intro w hw _
  have eq := image_slopeWindow φ (r i k) (f ∘ win i k)
  rw [he,show φ ∘ (f ∘ win i k) = j ∘ win i k from funext fun l => hf _] at eq
  obtain ⟨z,hz,rfl⟩ := (show w ∈ φ '' (↑(slopeWindow (r i k) (f ∘ win i k)) : Set B)
    from eq.symm ▸ (show w ∈ (↑(slopeWindow (j (q i k)) (j ∘ win i k)) : Set T.Point) from hw))
  rw [← map_add,coord]
  exact bound z hz

#print axioms chainTorusWindow
end Q484.JointCrystal

